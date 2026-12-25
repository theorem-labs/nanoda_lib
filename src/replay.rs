use crate::env::{Declar, Env, EnvLimit};
use crate::expr::Expr::*;
use crate::prerequisites::Requirement;
use crate::tc::{capture_check, CheckError, InferFlag, TypeChecker};
use crate::util::{new_fx_hash_set, new_fx_index_map, ExportFile, FxHashSet, LeanDag, NamePtr, TcCtx, VerifiedDerived};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

impl<'p> ExportFile<'p> {
    pub fn check_declar(&self, declaration: &Declar<'p>) {
        self.with_reconstructed(|verified, roots| {
            if !roots.is_empty() {
                return Err("a rejected prerequisite blocks derived declarations".into());
            }
            if declaration.is_derived() {
                return Ok(());
            }
            self.check_ordinary(verified, declaration).map_err(CheckError::into_message)
        }).unwrap_or_else(|error| panic!("{error}"));
    }

    pub fn check_all_declars_serial(&self) {
        self.check_declarations(1, false).unwrap_or_else(|error| panic!("{error}"));
    }

    pub fn check_all_declars(&self) {
        self.check_declarations(self.config.num_threads.max(1), false)
            .unwrap_or_else(|error| panic!("{error}"));
    }

    /// Run the reporting checker and return only independent declaration rejections.
    pub fn rejected_declarations(&self) -> Result<Vec<String>, String> {
        let mut failures = self.check_declarations(self.config.num_threads.max(1), true)?;
        failures.sort_unstable_by_key(|failure| self.declars.get_index_of(failure));
        let mut roots = new_fx_hash_set();
        for name in failures {
            if roots.is_empty() || !self.with_ctx(|ctx| ctx.visit_dependencies(name, |n| roots.contains(&n), |_| false)) {
                roots.insert(name);
            }
        }
        let mut names = self.with_ctx(|ctx| roots.into_iter()
            .map(|name| format!("{:?}", ctx.debug_print(name))).collect::<Vec<_>>());
        names.sort_unstable();
        Ok(names)
    }

    /// Freeze one arena containing only materialized, compared declarations in the index
    /// exposed to workers. The arena may also contain scratch subexpressions from reconstruction.
    fn with_reconstructed<A>(
        &self, check: impl FnOnce(&VerifiedDerived<'_>, FxHashSet<NamePtr<'p>>) -> Result<A, String>,
    ) -> Result<A, String> {
        let mut dag = LeanDag::new(&self.config);
        let mut ctx = TcCtx::new_reconstruction(self, &mut dag);
        let mut reconstructed = new_fx_index_map();
        let mut failures = Vec::new();
        for (index, (name, declaration)) in self.declars.iter().enumerate() {
            if !matches!(declaration, Declar::Quot { .. })
                && !self.mutual_block_sizes.get(name).is_some_and(|&(start, _)| start == index)
            {
                continue;
            }
            ctx.reset_reconstruction();
            let records = capture_check(|| {
                if matches!(declaration, Declar::Quot { .. }) {
                    let env = Env::new(&self.declars, &self.notations, EnvLimit::ByIndex(index))
                        .with_verified_derived(&reconstructed);
                    let primitive = crate::quot::reconstruct_quot(&mut ctx, &env, declaration)?;
                    let mut out = new_fx_index_map();
                    out.insert(*name, primitive);
                    Ok(out)
                } else {
                    ctx.reconstruct_inductive(declaration, &reconstructed)
                }
            }).map_err(CheckError::into_message).and_then(|result| result);
            match records {
                Ok(records) => reconstructed.extend(records),
                Err(reason) => failures.push((*name, reason)),
            }
        }
        let verified = VerifiedDerived {
            dag: ctx.dag,
            declars: reconstructed,
            unique_counter: ctx.unique_counter,
        };
        // Attribute quarantined failures using only their earlier prerequisites. No
        // dependent declaration runs until every unblocked mismatch has been refused.
        let roots = self.attribute_failed_blocks(&verified, failures)?;
        check(&verified, roots)
    }

    fn attribute_failed_blocks(
        &self, verified: &VerifiedDerived<'_>, failures: Vec<(NamePtr<'p>, String)>,
    ) -> Result<FxHashSet<NamePtr<'p>>, String> {
        let mut roots = new_fx_hash_set();
        let mut accepted = new_fx_hash_set();
        for (name, reason) in failures {
            let mut dependencies = self.with_ctx(|ctx| {
                let mut indices = Vec::new();
                ctx.visit_dependencies(name, |dependency| {
                    if let Some(index) = self.declars.get_index_of(&dependency) {
                        indices.push(index);
                    }
                    false
                }, |_| false);
                indices
            });
            dependencies.sort_unstable();
            let mut blocked = false;
            for index in dependencies {
                let (dependency, declaration) = self.declars.get_index(index).expect("visited declaration index");
                if roots.contains(dependency) {
                    blocked = true;
                    break;
                }
                if declaration.is_derived() || accepted.contains(dependency) {
                    continue;
                }
                match self.check_ordinary(verified, declaration) {
                    Ok(()) => { accepted.insert(*dependency); }
                    Err(CheckError::Rejected(_)) => {
                        roots.insert(*dependency);
                        blocked = true;
                        break;
                    }
                    Err(CheckError::Invalid(error)) => return Err(error),
                }
            }
            if !blocked {
                return Err(self.with_ctx(|ctx|
                    format!("cannot reconstruct derived block {:?}: {reason}", ctx.debug_print(name))));
            }
        }
        Ok(roots)
    }

    fn check_ordinary(&self, verified: &VerifiedDerived<'_>, declaration: &Declar<'p>) -> Result<(), CheckError> {
        debug_assert!(!declaration.is_derived());
        capture_check(|| {
            let mut dag = LeanDag::new(&self.config);
            let mut ctx = TcCtx::new_with_verified(self, &mut dag, verified);
            let info = *declaration.info();
            let env = Env::new(&self.declars, &self.notations, EnvLimit::ByName(info.name))
                .with_verified_derived(&verified.declars);
            let mut tc = TypeChecker::new(&mut ctx, &env, Some(info));
            // Only bodies of definitions, theorems, and opaques can switch to the closure.
            use Declar::*;
            tc.tc_cache.may_switch = matches!(declaration, Definition { .. } | Theorem { .. } | Opaque { .. });
            tc.check_declar_info(declaration);
            if let Definition { val, .. } | Theorem { val, .. } | Opaque { val, .. } = declaration {
                let inferred = tc.infer(*val, InferFlag::Check);
                tc.assert_def_eq(inferred, info.ty);
            }
        })
    }

    fn blocked_declarations(
        &self, verified: &VerifiedDerived<'_>, roots: &FxHashSet<NamePtr<'p>>,
    ) -> FxHashSet<NamePtr<'p>> {
        let mut blocked = roots.clone();
        if blocked.is_empty() {
            return blocked;
        }
        self.with_ctx(|ctx| {
            let mut available = new_fx_hash_set();
            for (name, declaration) in self.declars.iter() {
                if declaration.is_derived() {
                    if !verified.declars.contains_key(name) {
                        blocked.insert(*name);
                    }
                } else if ctx.visit_dependencies(*name, |n| blocked.contains(&n), |n| available.contains(&n)) {
                    blocked.insert(*name);
                } else {
                    available.insert(*name);
                }
            }
        });
        blocked
    }

    fn check_declarations(&self, workers: usize, report: bool) -> Result<Vec<NamePtr<'p>>, String> {
        let stack = self.config.stack_size_bytes;
        if stack == 0 {
            return Err("stack_size_bytes must be greater than zero".into());
        }
        std::thread::scope(|scope| {
            let preflight = std::thread::Builder::new().name("derived-preflight".into()).stack_size(stack)
                .spawn_scoped(scope, || self.with_reconstructed(|verified, roots| {
                    if !report && !roots.is_empty() {
                        return Err("a rejected prerequisite blocks derived declarations".into());
                    }
                    let blocked = self.blocked_declarations(verified, &roots);
                    let mut failures = self.run_verified_workers(verified, &blocked, workers, stack, report)?;
                    failures.extend(roots);
                    Ok(failures)
                }))
                .map_err(|error| format!("could not spawn derived preflight: {error}"))?;
            match preflight.join() {
                Ok(result) => result,
                Err(payload) => std::panic::resume_unwind(payload),
            }
        })
    }

    fn run_verified_workers(
        &self, verified: &VerifiedDerived<'_>, blocked: &FxHashSet<NamePtr<'p>>,
        workers: usize, stack: usize, report: bool,
    ) -> Result<Vec<NamePtr<'p>>, String> {
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let mut handles = Vec::new();
            for index in 0..workers {
                let handle = std::thread::Builder::new().name(format!("thread_{index}")).stack_size(stack)
                    .spawn_scoped(scope, || {
                        let mut rejected = Vec::new();
                        while let Some((name, declaration)) = self.declars.get_index(next.fetch_add(1, Relaxed)) {
                            if declaration.is_derived() || blocked.contains(name) {
                                continue;
                            }
                            match self.check_ordinary(verified, declaration) {
                                Ok(()) => (),
                                Err(CheckError::Rejected(_)) if report => rejected.push(*name),
                                Err(error) => return Err(error.into_message()),
                            }
                        }
                        Ok(rejected)
                    }).map_err(|error| format!("could not spawn checker worker {index}: {error}"))?;
                handles.push(handle);
            }
            let mut rejected = Vec::new();
            for handle in handles {
                match handle.join() {
                    Ok(result) => rejected.extend(result?),
                    Err(payload) => std::panic::resume_unwind(payload),
                }
            }
            Ok(rejected)
        })
    }
}

impl<'t, 'p: 't> TcCtx<'t, 'p> {
    fn push_prerequisite(&self, requirement: Requirement<'p>, names: &mut Vec<NamePtr<'t>>) {
        if let Some(name) = requirement.name {
            names.push(name);
            if requirement.constructors {
                if let Some(Declar::Inductive(ind)) = self.export_file.declars.get(&name) {
                    names.extend(ind.all_ctor_names.iter().copied());
                }
            }
        }
    }

    fn visit_dependencies(
        &self, name: NamePtr<'t>, mut visit: impl FnMut(NamePtr<'t>) -> bool,
        mut prune: impl FnMut(NamePtr<'t>) -> bool,
    ) -> bool {
        let mut seen_names = new_fx_hash_set();
        let mut seen_exprs = new_fx_hash_set();
        let mut names = vec![name];
        let mut exprs = Vec::new();
        while let Some(name) = names.pop() {
            if !seen_names.insert(name) {
                continue;
            }
            if visit(name) {
                return true;
            }
            if prune(name) {
                continue;
            }
            let Some(declaration) = self.export_file.declars.get(&name) else { continue };
            exprs.push(declaration.info().ty);
            match declaration {
                Declar::Definition { val, .. } | Declar::Theorem { val, .. } | Declar::Opaque { val, .. } =>
                    exprs.push(*val),
                Declar::Inductive(ind) => {
                    names.extend(ind.all_ind_names.iter().copied());
                    names.extend(ind.all_ctor_names.iter().copied());
                }
                Declar::Constructor(ctor) => names.push(ctor.inductive_name),
                Declar::Recursor(rec) => names.extend(rec.all_inductives.iter().copied()),
                Declar::Quot { info } => {
                    for requirement in self.export_file.prerequisites.for_quot(info.name) {
                        self.push_prerequisite(*requirement, &mut names);
                    }
                }
                Declar::Axiom { .. } => (),
            }
            while let Some(ptr) = exprs.pop() {
                if !seen_exprs.insert(ptr) {
                    continue;
                }
                let expression = self.read_expr(ptr);
                for requirement in self.export_file.prerequisites.for_expr(expression) {
                    self.push_prerequisite(requirement, &mut names);
                }
                match expression {
                    Const { name, .. } => names.push(name),
                    App { fun, arg, .. } => exprs.extend([fun, arg]),
                    Pi { binder_type, body, .. } | Lambda { binder_type, body, .. } =>
                        exprs.extend([binder_type, body]),
                    Let { binder_type, val, body, .. } => exprs.extend([binder_type, val, body]),
                    Proj { structure, .. } => exprs.push(structure),
                    _ => (),
                }
            }
        }
        false
    }
}
