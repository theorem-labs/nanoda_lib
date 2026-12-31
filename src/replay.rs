use crate::env::{Declar, DeclarMap, Env, EnvLimit};
use crate::tc::{capture_check, CheckError, InferFlag, TypeChecker};
use crate::util::{new_fx_index_map, ExportFile, LeanDag, TcCtx, VerifiedDerived};
use serde::Serialize;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::{Condvar, Mutex};

#[derive(Clone, PartialEq, Eq)]
enum Verdict {
    Pending,
    Accepted,
    Rejected(String),
    Blocked(usize),
}

impl Verdict {
    fn root(&self, unit: usize) -> Option<usize> {
        match self {
            Self::Rejected(_) => Some(unit),
            Self::Blocked(root) => Some(*root),
            _ => None,
        }
    }
}

#[derive(Serialize)]
pub struct TargetVerdict<'a> {
    name: &'a str,
    verdict: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    root: Option<String>,
}

#[derive(Serialize)]
pub struct TargetReport<'a> {
    pub targets: Vec<TargetVerdict<'a>>,
    pub rejections: BTreeMap<String, String>,
}

fn merge_root(current: &mut Option<usize>, new: Option<usize>) {
    if let Some(new) = new {
        *current = Some(current.map_or(new, |old| old.min(new)));
    }
}

struct QueueState {
    verdicts: Vec<Verdict>,
    ready: Vec<usize>,
    waiting_for: Vec<usize>,
    blocked: Vec<Option<usize>>,
    remaining: usize,
    stopped: bool,
}

impl QueueState {
    fn pop(&mut self) -> Option<(usize, Option<usize>)> {
        if self.stopped {
            return None;
        }
        self.ready.pop().map(|unit| (unit, self.blocked[unit]))
    }

    fn complete(&mut self, unit: usize, verdict: Verdict, dependents: &[usize]) {
        let root = verdict.root(unit);
        self.verdicts[unit] = verdict;
        self.remaining -= 1;
        for &dependent in dependents {
            if self.verdicts[dependent] == Verdict::Pending {
                merge_root(&mut self.blocked[dependent], root);
                self.waiting_for[dependent] -= 1;
                if self.waiting_for[dependent] == 0 {
                    self.ready.push(dependent);
                }
            }
        }
    }
}

struct ReadyQueue {
    state: Mutex<QueueState>,
    wake: Condvar,
}

impl ReadyQueue {
    fn take(&self) -> Option<(usize, Option<usize>)> {
        let mut state = self.state.lock().unwrap();
        loop {
            if let Some(work) = state.pop() {
                return Some(work);
            }
            if state.stopped || state.remaining == 0 {
                return None;
            }
            state = self.wake.wait(state).unwrap();
        }
    }

    fn complete(&self, unit: usize, verdict: Verdict, dependents: &[usize]) -> Option<(usize, Option<usize>)> {
        let mut state = self.state.lock().unwrap();
        if state.stopped {
            return None;
        }
        state.complete(unit, verdict, dependents);
        // Keep a ready successor on this worker when possible. A lone chain does not
        // need to wake the rest of the pool on every dependency handoff.
        let next = state.pop();
        if state.remaining == 0 || state.ready.len() > 1 {
            self.wake.notify_all();
        } else if state.ready.len() == 1 {
            self.wake.notify_one();
        }
        next
    }

    fn stop(&self) {
        self.state.lock().unwrap_or_else(std::sync::PoisonError::into_inner).stopped = true;
        self.wake.notify_all();
    }
}

impl<'p> ExportFile<'p> {
    pub fn check_declar(&self, declaration: &Declar<'p>) {
        let name = declaration.info().name;
        let index = self.declars.get_index_of(&name).expect("declaration belongs to the export");
        self.check_declarations(1, false, Some(self.plan.owners[index])).unwrap_or_else(|error| panic!("{error}"));
    }

    pub fn check_all_declars_serial(&self) {
        self.check_declarations(1, false, None).unwrap_or_else(|error| panic!("{error}"));
    }

    pub fn check_all_declars(&self) {
        self.check_declarations(self.config.num_threads.max(1), false, None)
            .unwrap_or_else(|error| panic!("{error}"));
    }

    pub fn check_targets<'a>(&self, targets: &'a [String], fail_fast: bool) -> Result<TargetReport<'a>, String> {
        let verdicts = self.check_declarations(self.config.num_threads.max(1), !fail_fast, None)?;
        self.with_ctx(|ctx| {
            let mut seen = HashSet::new();
            let mut units = Vec::with_capacity(targets.len());
            let mut root_labels = HashMap::new();
            for printed in targets {
                let name = ctx.read_target_name(printed)
                    .ok_or_else(|| format!("invalid target name '{printed}'"))?;
                if !seen.insert(name) {
                    return Err(format!("duplicate target declaration '{printed}'"));
                }
                let index = self.declars.get_index_of(&name)
                    .ok_or_else(|| format!("requested declaration '{printed}' is missing from the export"))?;
                let unit = self.plan.owners[index];
                units.push(unit);
                if matches!(verdicts[unit], Verdict::Rejected(_)) {
                    root_labels.insert(unit, printed.as_str());
                }
            }
            let root_name = |unit| root_labels.get(&unit).map(|name| (*name).to_owned())
                .unwrap_or_else(|| ctx.report_name(self.leader(unit).info().name));
            let mut rejections = BTreeMap::new();
            for (unit, verdict) in verdicts.iter().enumerate() {
                if let Verdict::Rejected(reason) = verdict {
                    let label = root_name(unit);
                    if (!root_labels.contains_key(&unit) && targets.contains(&label))
                        || rejections.insert(label.clone(), reason.clone()).is_some()
                    {
                        return Err(format!("ambiguous rejection label '{label}'"));
                    }
                }
            }
            let targets = targets.iter().zip(units).map(|(name, unit)| {
                let (verdict, root) = match &verdicts[unit] {
                    Verdict::Accepted => ("accepted", None),
                    Verdict::Rejected(_) => ("rejected", Some(name.clone())),
                    Verdict::Blocked(root) => ("skipped", Some(root_name(*root))),
                    Verdict::Pending => return Err(format!("requested declaration '{name}' was not checked")),
                };
                Ok(TargetVerdict { name, verdict, root })
            }).collect::<Result<Vec<_>, String>>()?;
            Ok(TargetReport { targets, rejections })
        })
    }

    fn leader(&self, unit: usize) -> &Declar<'p> {
        self.declars.get_index(self.plan.members[unit][0]).unwrap().1
    }

    fn prerequisite_root(&self, unit: usize, verdicts: &[Verdict]) -> Result<Option<usize>, String> {
        let mut root = None;
        for &dependency in &self.plan.dependencies[unit] {
            if verdicts[dependency] == Verdict::Pending {
                return Err("installation unit scheduled before its prerequisites".into());
            }
            merge_root(&mut root, verdicts[dependency].root(dependency));
        }
        Ok(root)
    }

    /// Verify derived installation units and their predecessors before sharing the arena.
    fn check_scheduled(&self, workers: usize, report: bool, only: Option<usize>) -> Result<Vec<Verdict>, String> {
        let mut preflight = vec![false; self.plan.members.len()];
        if let Some(unit) = only {
            preflight[unit] = true;
        }
        for &unit in self.plan.order.iter().rev() {
            if self.leader(unit).is_derived() {
                preflight[unit] = true;
            }
            if preflight[unit] {
                for &dependency in &self.plan.dependencies[unit] {
                    preflight[dependency] = true;
                }
            }
        }
        let mut verdicts = vec![Verdict::Pending; self.plan.members.len()];
        let mut dag = LeanDag::new(&self.config);
        let mut reconstructed = new_fx_index_map();
        let mut ctx = TcCtx::new_reconstruction(self, &mut dag);
        for &unit in &self.plan.order {
            if !preflight[unit] {
                continue;
            }
            if let Some(root) = self.prerequisite_root(unit, &verdicts)? {
                verdicts[unit] = Verdict::Blocked(root);
            } else if self.leader(unit).is_derived() {
                ctx.reset_reconstruction();
                let block = self.reconstruct_unit(&mut ctx, &reconstructed, unit)?;
                reconstructed.extend(block);
                verdicts[unit] = Verdict::Accepted;
            } else {
                let verified = VerifiedDerived { dag: &*ctx.dag, declars: &reconstructed, unique_counter: ctx.unique_counter };
                verdicts[unit] = self.check_ordinary(&verified, self.leader(unit), report)?;
            }
        }
        if only.is_none() {
            let verified = VerifiedDerived { dag: ctx.dag, declars: &reconstructed, unique_counter: ctx.unique_counter };
            self.check_remaining(&verified, &mut verdicts, workers, report)?;
        }
        Ok(verdicts)
    }

    fn reconstruct_unit<'t>(
        &'t self, ctx: &mut TcCtx<'t, 'p>, reconstructed: &DeclarMap<'t>, unit: usize,
    ) -> Result<DeclarMap<'t>, String> {
        let members = &self.plan.members[unit];
        let leader = self.leader(unit);
        capture_check(|| {
            for &index in members {
                let name = self.declars.get_index(index).unwrap().0;
                if let Some(reason) = self.derived_metadata_mismatches.get(name) {
                    return Err(format!("{reason} for {:?}", ctx.debug_print(*name)));
                }
            }
            if matches!(leader, Declar::Quot { .. }) {
                let mut family = new_fx_index_map();
                for &index in members {
                    let (name, declaration) = self.declars.get_index(index).unwrap();
                    let env = Env::new_w_temp_ext(&self.declars, Some(&family), &self.notations, EnvLimit::ByIndex(index))
                        .with_verified_derived(reconstructed);
                    let primitive = crate::quot::reconstruct_quot(ctx, &env, declaration)?;
                    family.insert(*name, primitive);
                }
                Ok(family)
            } else {
                ctx.reconstruct_inductive(leader, reconstructed)
            }
        }).map_err(CheckError::into_message).and_then(|result| result).map_err(|reason| {
            let name = self.with_ctx(|ctx| format!("{:?}", ctx.debug_print(leader.info().name)));
            format!("cannot reconstruct derived block {name}: {reason}")
        })
    }

    fn check_ordinary(
        &self, verified: &VerifiedDerived<'_>, declaration: &Declar<'p>, report: bool,
    ) -> Result<Verdict, String> {
        debug_assert!(!declaration.is_derived());
        match capture_check(|| {
            let mut dag = LeanDag::new(&self.config);
            let mut ctx = TcCtx::new_with_verified(self, &mut dag, verified);
            let info = *declaration.info();
            let env = Env::new(&self.declars, &self.notations, EnvLimit::ByName(info.name))
                .with_verified_derived(verified.declars);
            let mut tc = TypeChecker::new(&mut ctx, &env, Some(info));
            use Declar::*;
            tc.tc_cache.may_switch = matches!(declaration, Definition { .. } | Theorem { .. } | Opaque { .. });
            tc.check_declar_info(declaration);
            if let Definition { val, .. } | Theorem { val, .. } | Opaque { val, .. } = declaration {
                let inferred = tc.infer(*val, InferFlag::Check);
                tc.assert_def_eq(inferred, info.ty);
            }
        }) {
            Ok(()) => Ok(Verdict::Accepted),
            Err(CheckError::Rejected(reason)) if report => Ok(Verdict::Rejected(reason)),
            Err(error) => Err(error.into_message()),
        }
    }

    fn check_remaining(
        &self, verified: &VerifiedDerived<'_>, verdicts: &mut Vec<Verdict>, workers: usize, report: bool,
    ) -> Result<(), String> {
        if workers == 1 {
            for &unit in &self.plan.order {
                if verdicts[unit] != Verdict::Pending {
                    continue;
                }
                verdicts[unit] = if let Some(root) = self.prerequisite_root(unit, verdicts)? {
                    Verdict::Blocked(root)
                } else {
                    self.check_ordinary(verified, self.leader(unit), report)?
                };
            }
            return Ok(());
        }
        let size = verdicts.len();
        let mut state = QueueState {
            verdicts: std::mem::take(verdicts), ready: Vec::new(), waiting_for: vec![0; size],
            blocked: vec![None; size], remaining: 0, stopped: false,
        };
        for (unit, deps) in self.plan.dependencies.iter().enumerate() {
            if state.verdicts[unit] != Verdict::Pending {
                continue;
            }
            state.remaining += 1;
            for &dependency in deps {
                if state.verdicts[dependency] == Verdict::Pending {
                    state.waiting_for[unit] += 1;
                } else {
                    merge_root(&mut state.blocked[unit], state.verdicts[dependency].root(dependency));
                }
            }
            if state.waiting_for[unit] == 0 {
                state.ready.push(unit);
            }
        }
        let worker_count = workers.min(state.remaining);
        let queue = ReadyQueue { state: Mutex::new(state), wake: Condvar::new() };
        std::thread::scope(|scope| -> Result<(), String> {
            let mut handles = Vec::with_capacity(worker_count);
            for lane in 0..worker_count {
                let worker = std::thread::Builder::new().name(format!("thread_{lane}"))
                    .stack_size(self.config.stack_size_bytes).spawn_scoped(scope, || {
                        let checked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            while let Some(mut work) = queue.take() {
                                loop {
                                    let (unit, blocked) = work;
                                    let verdict = if let Some(root) = blocked {
                                        Verdict::Blocked(root)
                                    } else {
                                        self.check_ordinary(verified, self.leader(unit), report)?
                                    };
                                    let Some(next) = queue.complete(unit, verdict, &self.plan.dependents[unit]) else {
                                        break;
                                    };
                                    work = next;
                                }
                            }
                            Ok::<_, String>(())
                        }));
                        match checked {
                            Ok(Ok(())) => Ok(()),
                            Ok(Err(error)) => { queue.stop(); Err(error) }
                            Err(payload) => { queue.stop(); std::panic::resume_unwind(payload) }
                        }
                    });
                match worker {
                    Ok(handle) => handles.push(handle),
                    Err(error) => {
                        queue.stop();
                        return Err(format!("could not spawn checker worker {lane}: {error}"));
                    }
                }
            }
            for handle in handles {
                match handle.join() {
                    Ok(result) => result?,
                    Err(payload) => std::panic::resume_unwind(payload),
                }
            }
            Ok(())
        })?;
        *verdicts = queue.state.into_inner().unwrap().verdicts;
        Ok(())
    }

    fn check_declarations(&self, workers: usize, report: bool, only: Option<usize>) -> Result<Vec<Verdict>, String> {
        if self.config.stack_size_bytes == 0 {
            return Err("stack_size_bytes must be greater than zero".into());
        }
        std::thread::scope(|scope| {
            let scheduler = std::thread::Builder::new().name("export-scheduler".into())
                .stack_size(self.config.stack_size_bytes)
                .spawn_scoped(scope, || self.check_scheduled(workers, report, only))
                .map_err(|error| format!("could not spawn checker scheduler: {error}"))?;
            match scheduler.join() {
                Ok(result) => result,
                Err(payload) => std::panic::resume_unwind(payload),
            }
        })
    }
}
