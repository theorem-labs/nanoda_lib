use crate::env::{Declar, DeclarMap, Env, EnvLimit};
use crate::tc::{capture_check, CheckError, InferFlag, TypeChecker};
use crate::util::{new_fx_index_map, ExportFile, LeanDag, NamePtr, TcCtx, VerifiedDerived};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Verdict {
    Pending,
    Accepted,
    Rejected,
    Blocked,
}

impl<'p> ExportFile<'p> {
    pub fn check_declar(&self, declaration: &Declar<'p>) {
        let name = declaration.info().name;
        let index = self.declars.get_index_of(&name).expect("declaration belongs to the export");
        self.check_declarations(1, false, Some(index)).unwrap_or_else(|error| panic!("{error}"));
    }

    pub fn check_all_declars_serial(&self) {
        self.check_declarations(1, false, None).unwrap_or_else(|error| panic!("{error}"));
    }

    pub fn check_all_declars(&self) {
        self.check_declarations(self.config.num_threads.max(1), false, None)
            .unwrap_or_else(|error| panic!("{error}"));
    }

    /// Run the reporting checker and return only independent declaration rejections.
    pub fn rejected_declarations(&self) -> Result<Vec<String>, String> {
        let roots = self.check_declarations(self.config.num_threads.max(1), true, None)?;
        let mut names = self.with_ctx(|ctx| roots.into_iter()
            .map(|name| format!("{:?}", ctx.debug_print(name))).collect::<Vec<_>>());
        names.sort_unstable();
        Ok(names)
    }

    fn work_unit(&self, index: usize, declaration: &Declar<'p>) -> bool {
        match declaration {
            Declar::Constructor(_) | Declar::Recursor(_) => false,
            Declar::Inductive(ind) => self.mutual_block_sizes.get(&ind.info.name)
                .is_some_and(|&(start, _)| start == index),
            _ => true,
        }
    }

    fn prerequisite_verdict(&self, index: usize, verdicts: &[Verdict]) -> Result<Verdict, String> {
        let mut result = Verdict::Accepted;
        for &dependency in &self.dependencies[index] {
            match verdicts[dependency] {
                Verdict::Pending => return Err("declaration scheduled before its prerequisites".into()),
                Verdict::Blocked | Verdict::Rejected => result = Verdict::Blocked,
                Verdict::Accepted => (),
            }
        }
        Ok(result)
    }

    /// Every derived block and its earlier prerequisites run before the remaining ordinary work.
    /// A block is reconstructed only after those prerequisites have accepted verdicts.
    fn check_scheduled(&self, workers: usize, report: bool, only: Option<usize>) -> Result<Vec<NamePtr<'p>>, String> {
        let mut preflight = vec![false; self.declars.len()];
        if let Some(index) = only {
            preflight[index] = true;
        }
        for (index, (_, declaration)) in self.declars.iter().enumerate().rev() {
            if declaration.is_derived() && self.work_unit(index, declaration) {
                preflight[index] = true;
            }
            if preflight[index] {
                for &dependency in &self.dependencies[index] {
                    preflight[dependency] = true;
                }
            }
        }
        let mut verdicts = vec![Verdict::Pending; self.declars.len()];
        let mut dag = LeanDag::new(&self.config);
        let mut reconstructed = new_fx_index_map();
        let mut ctx = TcCtx::new_reconstruction(self, &mut dag);
        for (index, (_, declaration)) in self.declars.iter().enumerate() {
            if !preflight[index] || !self.work_unit(index, declaration) {
                continue;
            }
            if self.prerequisite_verdict(index, &verdicts)? == Verdict::Blocked {
                verdicts[index] = Verdict::Blocked;
            } else if declaration.is_derived() {
                ctx.reset_reconstruction();
                reconstructed.extend(self.reconstruct_block(&mut ctx, &reconstructed, index, declaration)?);
                verdicts[index] = Verdict::Accepted;
            } else {
                let verified = VerifiedDerived { dag: &*ctx.dag, declars: &reconstructed, unique_counter: ctx.unique_counter };
                verdicts[index] = self.check_ordinary(&verified, declaration, report)?;
            }
        }
        if only.is_none() {
            let verified = VerifiedDerived { dag: ctx.dag, declars: &reconstructed, unique_counter: ctx.unique_counter };
            self.check_remaining(&verified, &preflight, &mut verdicts, workers, report)?;
        }
        Ok(self.declars.keys().zip(verdicts).filter_map(|(&name, verdict)|
            (verdict == Verdict::Rejected).then_some(name)).collect())
    }

    fn reconstruct_block<'t>(
        &'t self, ctx: &mut TcCtx<'t, 'p>, reconstructed: &DeclarMap<'t>,
        index: usize, declaration: &Declar<'t>,
    ) -> Result<DeclarMap<'t>, String> {
        capture_check(|| {
            if matches!(declaration, Declar::Quot { .. }) {
                let env = Env::new(&self.declars, &self.notations, EnvLimit::ByIndex(index))
                    .with_verified_derived(reconstructed);
                let primitive = crate::quot::reconstruct_quot(ctx, &env, declaration)?;
                let mut out = new_fx_index_map();
                out.insert(declaration.info().name, primitive);
                Ok(out)
            } else {
                ctx.reconstruct_inductive(declaration, reconstructed)
            }
        }).map_err(CheckError::into_message).and_then(|result| result).map_err(|reason| {
            let name = self.with_ctx(|ctx| format!("{:?}", ctx.debug_print(self.declars.get_index(index).unwrap().0.clone())));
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
            Err(CheckError::Rejected(_)) if report => Ok(Verdict::Rejected),
            Err(error) => Err(error.into_message()),
        }
    }

    fn check_remaining(
        &self, verified: &VerifiedDerived<'_>, preflight: &[bool], verdicts: &mut [Verdict],
        workers: usize, report: bool,
    ) -> Result<(), String> {
        let mut levels = vec![0; self.declars.len()];
        let mut batches: Vec<Vec<usize>> = Vec::new();
        for (index, (_, declaration)) in self.declars.iter().enumerate() {
            if preflight[index] || !self.work_unit(index, declaration) {
                continue;
            }
            let level = self.dependencies[index].iter().copied().filter(|&dep| !preflight[dep])
                .map(|dep| levels[dep] + 1).max().unwrap_or(0);
            levels[index] = level;
            if batches.len() <= level {
                batches.resize_with(level + 1, Vec::new);
            }
            batches[level].push(index);
        }
        for batch in batches {
            let mut ready = Vec::new();
            for index in batch {
                if self.prerequisite_verdict(index, verdicts)? == Verdict::Blocked {
                    verdicts[index] = Verdict::Blocked;
                } else {
                    ready.push(index);
                }
            }
            let check = |index| self.check_ordinary(verified, self.declars.get_index(index).unwrap().1, report);
            if workers == 1 || ready.len() <= 1 {
                for index in ready {
                    verdicts[index] = check(index)?;
                }
                continue;
            }
            let next = std::sync::atomic::AtomicUsize::new(0);
            std::thread::scope(|scope| -> Result<(), String> {
                let mut handles = Vec::new();
                for lane in 0..workers.min(ready.len()) {
                    handles.push(std::thread::Builder::new().name(format!("thread_{lane}"))
                        .stack_size(self.config.stack_size_bytes).spawn_scoped(scope, || {
                            let mut completed = Vec::new();
                            while let Some(&index) = ready.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                                completed.push((index, check(index)?));
                            }
                            Ok::<_, String>(completed)
                        }).map_err(|error| format!("could not spawn checker worker {lane}: {error}"))?);
                }
                for handle in handles {
                    let completed = match handle.join() {
                        Ok(result) => result?,
                        Err(payload) => std::panic::resume_unwind(payload),
                    };
                    for (index, verdict) in completed {
                        verdicts[index] = verdict;
                    }
                }
                Ok(())
            })?;
        }
        Ok(())
    }

    fn check_declarations(&self, workers: usize, report: bool, only: Option<usize>) -> Result<Vec<NamePtr<'p>>, String> {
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
