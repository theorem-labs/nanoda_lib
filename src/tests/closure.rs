//! The exports in `test_resources/Closure` are of `ClosureInd.lean` and `Switch.lean` there, made with Lean
//! v4.36-machcsl-r24's leanexport; `bad_recursor.export` is `honest.export` changed by `craft.py` there. Lean's kernel
//! accepts `honest` and `switch_both`, and rejects `bad_recursor` ("Invalid recursor") and `switch_off_by_one`.
use crate::tests::util::test_export_file;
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

#[test]
fn inductive_with_non_transitive_field_types() { check_all("test_resources/Closure/honest.json") }

/// The recursor's minor premises take `T (b true)`, `T (c true)` and `T (c true)` for the constructors' `T (a true)`,
/// `T (b true)` and `T (a true)`: the first two comparisons hold, the third does not.
#[test]
#[should_panic]
fn recursor_refused_although_closure_joins_its_types() { check_inductives("test_resources/Closure/bad_recursor.json") }

/// The control of the test above: when an inductive check answers from the closure of the comparisons it already
/// accepted, `a true` and `c true` fall into one class and the bad recursor passes.
#[test]
fn control_closure_in_inductive_checks_accepts_bad_recursor() {
    crate::equiv::IN_INDUCTIVE_CHECKS.with(|c| c.set(true));
    check_inductives("test_resources/Closure/bad_recursor.json");
}

#[test]
fn equal_pairs_past_the_switch() { check_all("test_resources/Closure/switch_both.json") }

#[test]
#[should_panic]
fn false_claim_after_the_switch_refused() { check_all("test_resources/Closure/switch_off_by_one.json") }
