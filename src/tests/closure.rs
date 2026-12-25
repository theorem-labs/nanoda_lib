//! The exports in `test_resources/Closure` are of `ClosureInd.lean` and `Switch.lean` there, made with Lean
//! v4.36-machcsl-r24's leanexport; `bad_recursor.export` is `honest.export` changed by `craft.py` there. Lean's kernel
//! accepts `honest` and `switch_both`, and rejects `bad_recursor` ("Invalid recursor") and `switch_off_by_one`.
use crate::env::Declar;
use crate::tests::util::test_export_file;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::Path;

/// Checks the export's inductive declarations on this thread, where the control's flag is set.
fn check_inductives(config: &str) {
    test_export_file(Some(Path::new(config)), |export| {
        for declar in export.declars.values() {
            if let crate::env::Declar::Inductive(..) = declar {
                export.check_declar(declar);
            }
        }
    })
    .unwrap();
}

/// Checks every declaration of the export in workers with the default stack, which these deep comparisons need.
fn check_all(config: &str) {
    test_export_file(Some(Path::new(config)), |export| export.check_all_declars()).unwrap();
}

/// Checks the export's one theorem as `ExportFile::check_declar` checks a theorem, on a thread with the default worker
/// stack, and answers whether it was refused and whether its checker had switched to the closure when it ended.
fn check_theorem(config: &str) -> (bool, bool) {
    test_export_file(Some(Path::new(config)), |export| {
        let mut theorems = export.declars.values().filter(|d| matches!(d, Declar::Theorem { .. }));
        let (Some(d @ Declar::Theorem { val, .. }), None) = (theorems.next(), theorems.next()) else {
            panic!("{config} must hold one theorem")
        };
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(crate::util::default_stack_size_bytes())
                .spawn_scoped(s, || {
                    export.with_tc_and_declar(*d.info(), |tc| {
                        tc.tc_cache.may_switch = true;
                        let refused = catch_unwind(AssertUnwindSafe(|| {
                            tc.check_declar_info(d);
                            let inferred = tc.infer(*val, crate::tc::InferFlag::Check);
                            tc.assert_def_eq(inferred, d.info().ty);
                        }))
                        .is_err();
                        (refused, tc.tc_cache.equiv.is_some())
                    })
                })
                .unwrap()
                .join()
                .unwrap()
        })
    })
    .unwrap()
}

#[test]
fn inductive_with_non_transitive_field_types() { check_all("test_resources/Closure/honest.json") }

/// The recursor's minor premises take `T (b true)`, `T (c true)` and `T (c true)` for the constructors' `T (a true)`,
/// `T (b true)` and `T (a true)`: the first two comparisons hold, the third does not.
#[test]
#[should_panic]
fn recursor_refused_although_closure_joins_its_types() { check_inductives("test_resources/Closure/bad_recursor.json") }

/// Even when type checking can use the comparison closure, generated record
/// validation cannot use it to accept a differently written recursor.
#[test]
fn recursor_refused_even_with_closure_enabled() {
    crate::equiv::IN_INDUCTIVE_CHECKS.with(|c| c.set(true));
    check_inductives("test_resources/Closure/honest.json");
    let error = catch_unwind(|| check_inductives("test_resources/Closure/bad_recursor.json"))
        .expect_err("a differently written recursor must be refused");
    assert!(error.downcast_ref::<String>().is_some_and(|message| message.contains("derived recursor")), "{error:?}");
}

/// `both` switches to the closure in its first conjunct, and its second conjunct is accepted after the switch.
#[test]
fn equal_pairs_past_the_switch() {
    assert_eq!(check_theorem("test_resources/Closure/switch_both.json"), (false, true))
}

/// `off_by_one` switches in its first conjunct, and its false second conjunct is still refused.
#[test]
fn false_claim_after_the_switch_refused() {
    assert_eq!(check_theorem("test_resources/Closure/switch_off_by_one.json"), (true, true))
}
