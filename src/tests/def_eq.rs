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
