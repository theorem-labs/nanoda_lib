//! Definitional equality checks that Lean's kernel settles cheaply. Each export is generated from
//! the `.lean` file in its directory under `test_resources`, which gives the commands.
use crate::tests::util::{test_export_file, test_export_file_should_panic};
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
