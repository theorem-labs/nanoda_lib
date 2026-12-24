//! Definitional equality checks, against what Lean's kernel does. Each export is generated from
//! the `.lean` file in its directory under `test_resources`, which gives the commands; the last
//! tests build their terms directly.
use crate::env::EnvLimit;
use crate::expr::BinderStyle::Default;
use crate::tc::TypeChecker;
use crate::tests::util::{test_ctx, test_export_file, test_export_file_should_panic};
use crate::util::{ExprPtr, TcCtx};
use std::error::Error;
use std::path::Path;

fn accepts_all(config: &str) {
    test_export_file(Some(Path::new(config)), |export| {
        for declar in export.declars.values() {
            export.check_declar(declar);
        }
    })
    .unwrap();
}

fn rejects_one(config: &str) {
    test_export_file_should_panic(Some(Path::new(config)), |export| {
        for declar in export.declars.values() {
            export.check_declar(declar);
        }
    })
}

/// `f a = g 0` with `f g : Nat → Tag`, where `Tag` has no fields and `a` takes a million nested
/// recursor steps to reduce. The applications have different heads, so `a` must not be reduced.
#[test]
fn app_heads_differ_args_not_reduced() { accepts_all("test_resources/DefEqApp/heads_differ.json") }

/// `f 0 = g 0` with `f g : Nat → Nat`: equal arguments do not make different heads equal.
#[test]
#[should_panic(expected = "assertion failed")]
fn app_heads_differ_rejected() { rejects_one("test_resources/DefEqApp/heads_differ_nat.json") }

/// `arrows 64 Nat = arrows 64 Nat'`, where `arrows (n + 1) t = arrows n t → arrows n t` is a
/// term of 65 distinct nodes. Each pair of arrows is decided by comparing binders, and is met
/// about `2 ^ 64` times unless its first answer is remembered.
#[test]
fn success_cache_binders() { accepts_all("test_resources/DefEqCache/arrows.json") }

/// As `success_cache_binders`, with each arrow produced by reducing a `Nat.rec` application
/// before the binders are compared.
#[test]
fn success_cache_binders_after_reduction() { accepts_all("test_resources/DefEqCache/arrows_by_rec.json") }

/// `arrows 64 Nat = arrows 64 Nat' ∧ arrows 64 Nat = arrows 64 Bool`: the equalities recorded for
/// the first conjunct must not decide the second.
#[test]
#[should_panic(expected = "assertion failed")]
fn success_cache_rejects_other_base() { rejects_one("test_resources/DefEqCache/arrows_bad.json") }

/// The entries into `decide_def_eq` that `def_eq(lhs, rhs)` makes, as the closure's switch rule
/// counts them, and its answer.
fn core_entries<'t>(tc: &mut TypeChecker<'_, 't, '_>, lhs: ExprPtr<'t>, rhs: ExprPtr<'t>) -> (u64, bool) {
    let before = tc.tc_cache.core_steps;
    let r = tc.def_eq(lhs, rhs);
    (tc.tc_cache.core_steps - before, r)
}

/// A free variable `name : ty`.
fn free<'t>(ctx: &mut TcCtx<'t, '_>, name: &'static str, ty: ExprPtr<'t>) -> ExprPtr<'t> {
    let name = ctx.str1(name);
    ctx.mk_unique(name, Default, ty)
}

/// `Prop → Prop → Prop`.
fn binary_prop_fn_type<'t>(ctx: &mut TcCtx<'t, '_>) -> ExprPtr<'t> {
    let prop = ctx.mk_sort(ctx.zero());
    let (p, q) = (ctx.str1("p"), ctx.str1("q"));
    let arrow = ctx.mk_pi(q, Default, prop, prop);
    ctx.mk_pi(p, Default, prop, arrow)
}

fn app2<'t>(ctx: &mut TcCtx<'t, '_>, f: ExprPtr<'t>, a: ExprPtr<'t>, b: ExprPtr<'t>) -> ExprPtr<'t> {
    let fa = ctx.mk_app(f, a);
    ctx.mk_app(fa, b)
}

/// `f a b =?= f a c` for free variables `f : Prop → Prop → Prop` and `a b c : Prop`, asked twice.
/// Lean's kernel remembers no failed comparison, so it compares the arguments again, and the switch
/// rule counts the second query as it counted the first.
#[test]
fn failed_comparison_decided_again() -> Result<(), Box<dyn Error>> {
    test_ctx(None, |ctx| {
        let prop = ctx.mk_sort(ctx.zero());
        let fun_ty = binary_prop_fn_type(ctx);
        let f = free(ctx, "f", fun_ty);
        let [a, b, c] = ["a", "b", "c"].map(|n| free(ctx, n, prop));
        let lhs = app2(ctx, f, a, b);
        let rhs = app2(ctx, f, a, c);
        ctx.with_tc(EnvLimit::Empty, |tc| {
            let first = core_entries(tc, lhs, rhs);
            assert_eq!(first, (4, false));
            assert_eq!(core_entries(tc, lhs, rhs), first);
        })
    })
}

/// `fun (x : Prop) => f x b` against `fun (x : T) => f x ((fun z => z) b)`, for two spellings `T` of
/// `(fun z => z) Prop`. Lean's kernel opens each comparison of binders with a new free variable, so
/// the bodies of the second query are new terms and their arguments are compared again; a variable
/// reused at the same depth would make the second body pair the first one, already recorded equal.
#[test]
fn binder_comparison_opens_a_new_variable() -> Result<(), Box<dyn Error>> {
    test_ctx(None, |ctx| {
        let prop = ctx.mk_sort(ctx.zero());
        let one = ctx.succ(ctx.zero());
        let ty = ctx.mk_sort(one);
        let v0 = ctx.mk_var(0);
        let fun_ty = binary_prop_fn_type(ctx);
        let f = free(ctx, "f", fun_ty);
        let b = free(ctx, "b", prop);
        let (x, z, w) = (ctx.str1("x"), ctx.str1("z"), ctx.str1("w"));
        let id_prop = ctx.mk_lambda(z, Default, prop, v0);
        let b_redex = ctx.mk_app(id_prop, b);
        let lhs_body = app2(ctx, f, v0, b);
        let rhs_body = app2(ctx, f, v0, b_redex);
        let lhs = ctx.mk_lambda(x, Default, prop, lhs_body);
        let [rhs1, rhs2] = [z, w].map(|n| {
            let id_ty = ctx.mk_lambda(n, Default, ty, v0);
            let binder_ty = ctx.mk_app(id_ty, prop);
            ctx.mk_lambda(x, Default, binder_ty, rhs_body)
        });
        assert_ne!(rhs1, rhs2);
        ctx.with_tc(EnvLimit::Empty, |tc| {
            let first = core_entries(tc, lhs, rhs1);
            assert_eq!(first, (6, true));
            assert_eq!(core_entries(tc, lhs, rhs2), first);
        })
    })
}
