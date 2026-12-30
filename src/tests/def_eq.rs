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

/// Runs `f` on a worker with the stack the checker gives its own workers, which the deep comparisons of the
/// exports need, and passes a panic on to the caller so that `should_panic` still reads it.
pub(crate) fn with_checker_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(crate::util::default_stack_size_bytes())
            .spawn_scoped(s, f)
            .unwrap()
            .join()
            .unwrap_or_else(|e| std::panic::resume_unwind(e))
    })
}

/// What a query answered from a record costs the closure's switch rule: one entry, as any other entry into
/// `decide_def_eq` costs. A record that charged the first decision's steps instead would double the count of
/// every pair whose decision already contained one, and the sum passed `u64` on a real export.
const RECORDED_QUERY_STEPS: u64 = 1;

/// `f a b =?= f a c` for free variables `f : Prop → Prop → Prop` and `a b c : Prop`, asked twice in the fast
/// pass. The first query decides it and records the pair; the second is answered from that record for one step.
/// Lean's kernel keeps a failed comparison only for the argument comparison of lazy delta reduction and decides
/// this one again.
///
/// A record is NOT a fact that stands for the rest of the declaration: this checker keeps learning pairs, and
/// `eager_mode` changes what a decision may do, so a pair refused earlier can be one this checker would now
/// accept. Nothing here rests on the opposite: records exist only in the fast pass, which runs only for a
/// declaration that reached the plain pass's limit, and a fast pass that fails is thrown away
/// (`ExportFile::check_declar`). The plain pass writes and reads none.
/// What the records buy is the sub-questions of a large comparison, which is what a proof whose sub-questions
/// repeat needs: without them one theorem of a large export grew past 120 GiB without finishing.
#[test]
fn failed_comparison_answered_from_the_record() -> Result<(), Box<dyn Error>> {
    test_ctx(None, |ctx| {
        let prop = ctx.mk_sort(ctx.zero());
        let fun_ty = binary_prop_fn_type(ctx);
        let f = free(ctx, "f", fun_ty);
        let [a, b, c] = ["a", "b", "c"].map(|n| free(ctx, n, prop));
        let lhs = app2(ctx, f, a, b);
        let rhs = app2(ctx, f, a, c);
        ctx.with_tc(EnvLimit::Empty, |tc| {
            let _fast = crate::util::pass::begin(true, None, false);
            assert_eq!(core_entries(tc, lhs, rhs), (4, false));
            // Two records: the pair asked, and the argument pair `b =?= c` its decision answered `false`.
            assert_eq!(tc.tc_cache.false_cache.len(), 2);
            assert_eq!(core_entries(tc, lhs, rhs), (RECORDED_QUERY_STEPS, false));
            // Every later query costs the same one step: the cost of a hit is not the cost of the decision it
            // stands for, which would grow with each level that contains a hit.
            assert_eq!(core_entries(tc, lhs, rhs), (RECORDED_QUERY_STEPS, false));
            // The plain pass reads no record and decides the pair again, exactly as the reference kernel does.
            let _plain = crate::util::pass::begin(false, None, false);
            assert_eq!(core_entries(tc, lhs, rhs), (4, false));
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
            let _fast = crate::util::pass::begin(true, None, false);
            let first = core_entries(tc, lhs, rhs1);
            assert_eq!(first, (6, true));
            assert_eq!(core_entries(tc, lhs, rhs2), first);
        })
    })
}

/// `fun (x : Prop) => h (fun (y : Prop) => f x y)` against `fun (x : Prop) => h (fun (y : Prop) => f y x)`,
/// for free variables `f : Prop -> Prop -> Prop` and `h : (Prop -> Prop) -> Prop`. The inner binder has the type
/// of the outer one and is opened by its own comparison, so a checker that gives every binder of a type one
/// variable must still give this one a new variable: with the outer variable the two bodies would both read
/// `f v v` and a false claim would be accepted.
#[test]
fn inner_binder_does_not_take_the_variable_of_the_body_it_sits_in() -> Result<(), Box<dyn Error>> {
    test_ctx(None, |ctx| {
        let prop = ctx.mk_sort(ctx.zero());
        let fun_ty = binary_prop_fn_type(ctx);
        let f = free(ctx, "f", fun_ty);
        let (x, y, k) = (ctx.str1("x"), ctx.str1("y"), ctx.str1("k"));
        let arrow = ctx.mk_pi(y, Default, prop, prop);
        let h_ty = ctx.mk_pi(k, Default, arrow, prop);
        let h = free(ctx, "h", h_ty);
        let (v0, v1) = (ctx.mk_var(0), ctx.mk_var(1));
        let [lhs, rhs] = [(v1, v0), (v0, v1)].map(|(a, b)| {
            let body = app2(ctx, f, a, b);
            let inner = ctx.mk_lambda(y, Default, prop, body);
            let applied = ctx.mk_app(h, inner);
            ctx.mk_lambda(x, Default, prop, applied)
        });
        assert_ne!(lhs, rhs);
        ctx.with_tc(EnvLimit::Empty, |tc| {
            let _fast = crate::util::pass::begin(true, None, false);
            assert!(!tc.def_eq(lhs, rhs));
        })
    })
}

/// `fun (x y : Prop) => x` against `fun (x y : Prop) => y`: two binders of the same type, side by side in one
/// comparison. Each must have its own variable from the moment it is opened, or both bodies read the same
/// variable and a false claim is accepted.
#[test]
fn sibling_binders_of_one_type_get_their_own_variables() -> Result<(), Box<dyn Error>> {
    test_ctx(None, |ctx| {
        let prop = ctx.mk_sort(ctx.zero());
        let (x, y) = (ctx.str1("x"), ctx.str1("y"));
        let (v0, v1) = (ctx.mk_var(0), ctx.mk_var(1));
        let [lhs, rhs] = [v1, v0].map(|body| {
            let inner = ctx.mk_lambda(y, Default, prop, body);
            ctx.mk_lambda(x, Default, prop, inner)
        });
        assert_ne!(lhs, rhs);
        ctx.with_tc(EnvLimit::Empty, |tc| {
            let _fast = crate::util::pass::begin(true, None, false);
            assert!(!tc.def_eq(lhs, rhs))
        })
    })
}

/// `fun (A : Type) (x y : A) => x` against `fun (A : Type) (x y : A) => y`: the type of the two inner binders is
/// the variable opened for `A`, so their type is the same pointer and they are told apart by nothing but each
/// having its own variable.
#[test]
fn binders_whose_type_is_an_open_variable_get_their_own_variables() -> Result<(), Box<dyn Error>> {
    test_ctx(None, |ctx| {
        let one = ctx.succ(ctx.zero());
        let ty = ctx.mk_sort(one);
        let (a, x, y) = (ctx.str1("A"), ctx.str1("x"), ctx.str1("y"));
        let (v0, v1) = (ctx.mk_var(0), ctx.mk_var(1));
        let [lhs, rhs] = [v1, v0].map(|body| {
            let inner = ctx.mk_lambda(y, Default, v1, body);
            let middle = ctx.mk_lambda(x, Default, v0, inner);
            ctx.mk_lambda(a, Default, ty, middle)
        });
        assert_ne!(lhs, rhs);
        ctx.with_tc(EnvLimit::Empty, |tc| {
            let _fast = crate::util::pass::begin(true, None, false);
            assert!(!tc.def_eq(lhs, rhs))
        })
    })
}

/// A variable leaves its binder in what the caches keep: the first comparison fills them with terms that hold the
/// variable of a `Prop` binder, and the second comparison, which opens a `Prop` binder of its own and so takes the
/// same variable, must still be decided on its own terms.
#[test]
fn a_later_comparison_that_takes_the_same_variable_is_still_decided() -> Result<(), Box<dyn Error>> {
    test_ctx(None, |ctx| {
        let prop = ctx.mk_sort(ctx.zero());
        let fun_ty = binary_prop_fn_type(ctx);
        let f = free(ctx, "f", fun_ty);
        let [b, c] = ["b", "c"].map(|n| free(ctx, n, prop));
        let (x, z) = (ctx.str1("x"), ctx.str1("z"));
        let v0 = ctx.mk_var(0);
        let id_prop = ctx.mk_lambda(z, Default, prop, v0);
        let b_redex = ctx.mk_app(id_prop, b);
        let [plain, redex, other] = [b, b_redex, c].map(|arg| {
            let body = app2(ctx, f, v0, arg);
            ctx.mk_lambda(x, Default, prop, body)
        });
        ctx.with_tc(EnvLimit::Empty, |tc| {
            let _fast = crate::util::pass::begin(true, None, false);
            assert!(tc.def_eq(plain, redex));
            assert!(!tc.def_eq(plain, other));
            assert!(!tc.def_eq(redex, other));
        })
    })
}

/// Over the same two exports, no binder takes a canonical variable that is already free in the terms of its own
/// comparison. That is the capture the open guard forbids, and it is what makes the reuse sound. A plain limit
/// of 0 sends every declaration to the fast pass, where the shared variables live.
#[test]
fn no_binder_takes_a_variable_that_is_free_in_its_comparison() {
    with_checker_stack(|| {
        use crate::util::{canon_checks, pass};
        let zero = pass::Limit { steps: 0, terms: u64::MAX };
        pass::with_limits(zero, pass::FAST_LIMIT, || {
            canon_checks::with(true, false, || {
                accepts_all("test_resources/Closure/honest.json");
                accepts_all("test_resources/Deep/deep.json");
            })
        });
        assert!(
            canon_checks::capture_asked() > 0,
            "no canonical variable was taken, so this check enumerated nothing"
        );
        assert_eq!(canon_checks::captures(), 0);
    })
}

/// The control of the check above: with the open guard dropped, the inner binder of `fun (x y : Prop) => x`
/// takes the variable its own comparison opened for `x`, and the check must fire.
#[test]
#[should_panic(expected = "CAPTURE")]
fn the_capture_check_fires_when_the_open_guard_is_dropped() {
    use crate::util::canon_checks;
    let _ = test_ctx(None, |ctx| {
        let prop = ctx.mk_sort(ctx.zero());
        let (x, y) = (ctx.str1("x"), ctx.str1("y"));
        let (v0, v1) = (ctx.mk_var(0), ctx.mk_var(1));
        let [lhs, rhs] = [v1, v0].map(|body| {
            let inner = ctx.mk_lambda(y, Default, prop, body);
            ctx.mk_lambda(x, Default, prop, inner)
        });
        ctx.with_tc(EnvLimit::Empty, |tc| {
            let _fast = crate::util::pass::begin(true, None, false);
            canon_checks::with(true, true, || tc.def_eq(lhs, rhs))
        })
    });
}

/// The case a reviewer reproduced on the first repair, as a test: a record can refuse what the plain rules
/// accept, and the plain pass must not carry the fault.
///
/// `T : @Eq.rec A a motive Prop ((fun n => n) b) h`, with `x y : T`. Deciding `x =?= y` by proof irrelevance
/// asks whether `T` is a proposition, which needs the K-reduction of `Eq.rec`, which asks
/// `@Eq A a ((fun n => n) b) =?= @Eq A a a`. Where that pair was asked once before and answered `false`, the
/// fast pass answers it from the record, K does not fire, and the stuck reduction refuses the whole comparison
/// (here as the panic "expected a sort" of `infer`). The plain pass reads no record, so it decides the pair
/// again and accepts, which is what the reference kernel does.
///
/// `eq_cache` is given the pair `a =?= b` before the second question, which stands for what the closure learns
/// as a declaration goes on: it is the premise under which a record goes out of date.
fn k_case_under(fast_rules: bool) -> Result<bool, String> {
    use crate::util::SortedPair;
    let cfg = Path::new("test_resources/DefEqCache/arrows.json");
    test_ctx(Some(cfg), |ctx| {
        let z = ctx.zero();
        let one = ctx.succ(z);
        let two = ctx.succ(one);
        let prop = ctx.mk_sort(z);
        let ty = ctx.mk_sort(one);
        let a_ty = free(ctx, "A", ty);
        let [a, b] = ["a", "b"].map(|n| free(ctx, n, a_ty));
        let (n, pname) = (ctx.str1("n"), ctx.str1("p"));
        let v0 = ctx.mk_var(0);
        let id = ctx.mk_lambda(n, Default, a_ty, v0);
        let b_redex = ctx.mk_app(id, b);
        let l1 = ctx.alloc_levels_slice(&[one]);
        let l21 = ctx.alloc_levels_slice(&[two, one]);
        let eq_name = ctx.str1("Eq");
        let eq = ctx.mk_const(eq_name, l1);
        let eq_a = ctx.foldl_apps(eq, [a_ty, a].into_iter());
        let eq_ab = ctx.mk_app(eq_a, b_redex);
        let eq_aa = ctx.mk_app(eq_a, a);
        let eq_av = ctx.mk_app(eq_a, v0);
        let inner = ctx.mk_lambda(pname, Default, eq_av, ty);
        let motive = ctx.mk_lambda(n, Default, a_ty, inner);
        let h = free(ctx, "h", eq_ab);
        let rec_name = ctx.str2("Eq", "rec");
        let rec = ctx.mk_const(rec_name, l21);
        let s = ctx.foldl_apps(rec, [a_ty, a, motive, prop, b_redex, h].into_iter());
        let t_ty = free(ctx, "T", s);
        let [x, y] = ["x", "y"].map(|n| free(ctx, n, t_ty));
        ctx.with_tc(EnvLimit::PpUnlimited, |tc| {
            assert!(tc.env.get_recursor(&rec_name).unwrap().is_k, "the case needs a K-like recursor");
            let _pass = crate::util::pass::begin(fast_rules, None, false);
            assert!(!tc.def_eq(eq_ab, eq_aa), "the pair this case turns on must answer false");
            tc.tc_cache.eq_cache.insert(SortedPair::new(a, b));
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| tc.def_eq(x, y))).map_err(|e| {
                e.downcast_ref::<&str>()
                    .map(|s| s.to_string())
                    .or_else(|| e.downcast_ref::<String>().cloned())
                    .unwrap_or_else(|| "panic".to_string())
            })
        })
    })
    .unwrap()
}

#[test]
fn the_plain_pass_accepts_what_a_record_refuses() {
    let fast = k_case_under(true);
    assert!(fast.is_err() || fast == Ok(false), "the fast pass was expected to fail here, it gave {:?}", fast);
    assert_eq!(k_case_under(false), Ok(true), "the plain pass must accept this comparison");
}

/// A record answers only the `eager_mode` it was made in. `eager_mode` changes what `decide_def_eq` may do
/// (`tc.rs`, the `Bool.true` branch), so an answer found under one setting says nothing about the other. Were
/// the key the pair alone, the second query below would be answered from the first query's record for one step.
#[test]
fn a_record_does_not_answer_the_other_eager_mode() -> Result<(), Box<dyn Error>> {
    test_ctx(None, |ctx| {
        let prop = ctx.mk_sort(ctx.zero());
        let fun_ty = binary_prop_fn_type(ctx);
        let f = free(ctx, "f", fun_ty);
        let [a, b, c] = ["a", "b", "c"].map(|n| free(ctx, n, prop));
        let lhs = app2(ctx, f, a, b);
        let rhs = app2(ctx, f, a, c);
        ctx.with_tc(EnvLimit::Empty, |tc| {
            let _fast = crate::util::pass::begin(true, None, false);
            assert_eq!(core_entries(tc, lhs, rhs), (4, false));
            assert_eq!(core_entries(tc, lhs, rhs), (RECORDED_QUERY_STEPS, false));
            tc.ctx.eager_mode = true;
            // The same pair, the other mode: no record answers it, so it is decided again.
            assert_eq!(core_entries(tc, lhs, rhs), (4, false));
            tc.ctx.eager_mode = false;
        })
    })
}
