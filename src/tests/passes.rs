//! The driver's three passes (`ExportFile::check_declar`): the plain pass with a limit, the fast pass, and the
//! plain pass without a limit.
//!
//! The exports under `test_resources/Crafted` are `Closure/honest.export` with the lines of a `.tail` added. Each
//! is a theorem built so that the fast rules and the reference rules can part ways, and each expected answer
//! below is the one the reference checker (nanoda at 00df06b0) gives.
use crate::tests::def_eq::with_checker_stack;
use crate::tests::util::test_export_file;
use crate::util::pass::{self, Limit, FAST_LIMIT, PLAIN_LIMIT};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};

/// `Closure/honest.export` with `Crafted/<name>.tail` added, and a config for it, in a new directory for each call:
/// tests run in parallel, and several of them read the same crafted file, which one of them could otherwise be
/// writing again at that moment.
fn crafted(name: &str) -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("nanoda-crafted-{}-{}-{}", std::process::id(), n, name));
    std::fs::create_dir_all(&dir).unwrap();
    let mut export = std::fs::read_to_string("test_resources/Closure/honest.export").unwrap();
    if !export.ends_with('\n') {
        export.push('\n');
    }
    export.push_str(&std::fs::read_to_string(format!("test_resources/Crafted/{name}.tail")).unwrap());
    let export_path = dir.join("export");
    std::fs::write(&export_path, export).unwrap();
    let config = serde_json::json!({
        "export_file_path": export_path,
        "permitted_axioms": [],
        "unpermitted_axiom_hard_error": true,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
    });
    let config_path = dir.join("config.json");
    std::fs::write(&config_path, config.to_string()).unwrap();
    config_path
}

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    e.downcast_ref::<&str>()
        .map(|s| s.to_string())
        .or_else(|| e.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "a panic without a message".to_string())
}

/// Every declaration of the export through `check_declar`, under `limits` (plain, fast) or the real ones, on a
/// worker with the checker's stack. `Ok` when all are accepted, else the first refusal's message; and the passes
/// begun, by kind: [plain with a limit, fast, plain without a limit].
fn verdict(config: &Path, limits: Option<(Limit, Limit)>) -> (Result<(), String>, [u64; 3]) {
    let config = config.to_path_buf();
    with_checker_stack(move || {
        pass::reset_begun();
        let run = || {
            catch_unwind(AssertUnwindSafe(|| {
                test_export_file(Some(&config), |export| {
                    for declar in export.declars.values() {
                        export.check_declar(declar);
                    }
                })
                .unwrap()
            }))
            .map_err(panic_text)
        };
        let r = match limits {
            Some((plain, fast)) => pass::with_limits(plain, fast, run),
            None => run(),
        };
        (r, pass::begun())
    })
}

const fn steps(n: u64) -> Limit { Limit { steps: n, terms: u64::MAX } }

/// The crafted files the reference checker accepts, and those it refuses.
const ACCEPTED: [&str; 4] = ["stale", "lost", "keager_control", "kclosure_control"];
const REFUSED: [&str; 5] = ["shared", "records", "eager", "keager", "kclosure"];

/// At the real limits every crafted file is decided by the plain pass alone, with the reference answer.
#[test]
fn crafted_files_get_the_reference_answer() {
    for name in ACCEPTED {
        let (r, begun) = verdict(&crafted(name), None);
        assert_eq!(r, Ok(()), "{name} must be accepted");
        assert_eq!(begun[1], 0, "{name}: no declaration should have reached the fast pass");
    }
    for name in REFUSED {
        let (r, begun) = verdict(&crafted(name), None);
        assert!(r.is_err(), "{name} must be refused");
        assert_eq!(begun[1], 0, "{name}: no declaration should have reached the fast pass");
    }
}

/// With a plain limit of 0, every declaration that takes a step goes on to the fast pass, so the fast rules decide
/// it and, where they do not accept, the plain pass without a limit. The answers must still be the reference ones,
/// except for `kclosure` (below).
#[test]
fn crafted_files_get_the_reference_answer_through_the_fast_pass() {
    for name in ACCEPTED {
        let (r, begun) = verdict(&crafted(name), Some((steps(0), FAST_LIMIT)));
        assert_eq!(r, Ok(()), "{name} must be accepted");
        assert!(begun[1] > 0, "{name}: the fast pass never ran, so this says nothing about it");
    }
    for name in REFUSED.iter().filter(|n| **n != "kclosure") {
        let (r, begun) = verdict(&crafted(name), Some((steps(0), FAST_LIMIT)));
        assert!(r.is_err(), "{name} must be refused");
        assert!(begun[1] > 0 && begun[2] > 0, "{name}: the fast pass and the third pass must both have run");
    }
}

/// The difference that remains, stated as a test. The reference rules refuse `kclosure` because the closure
/// (`crate::equiv`) learns an equality that lets a K reduction fire; the fast pass does not switch to the closure,
/// so the two terms stay stuck and congruence accepts them. Nothing false is accepted: the theorem is true. At
/// the real limit the plain pass refuses it after 840,532 of the limit's steps and the fast pass never runs;
/// below that the fast pass runs and accepts.
#[test]
fn kclosure_is_refused_at_the_real_limit_and_accepted_by_the_fast_pass_below_it() {
    let config = crafted("kclosure");
    let (r, begun) = verdict(&config, None);
    assert!(r.is_err(), "the plain pass must refuse kclosure at the real limit");
    assert_eq!(begun[1], 0);
    let (r, begun) = verdict(&config, Some((steps(50_000), FAST_LIMIT)));
    assert_eq!(r, Ok(()), "below its steps the fast pass accepts kclosure; if this changed, update the comment");
    assert!(begun[1] > 0);
}

/// `keager_costly`: the reference rules refuse it after 21,240,756 of the limit's steps. A record made before
/// eager mode learned the pair equal would keep a K reduction from firing, and the fast pass would accept;
/// forgetting the records when eager mode goes on and off (`TypeChecker::forget_fast_facts`) makes the fast pass
/// refuse it too, so the third pass gives the reference answer. The plain limit here is below its steps, so the
/// fast pass runs.
#[test]
fn keager_costly_is_refused_when_the_fast_pass_decides_it() {
    let (r, begun) = verdict(&crafted("keager_costly"), Some((steps(1_000_000), FAST_LIMIT)));
    assert!(r.is_err(), "keager_costly must be refused");
    assert!(begun[1] > 0, "the fast pass never ran, so this says nothing about it");
}

/// The limit's count sees reduction: `whnf-200000` reduces a term 200,000 times, which the closure's switch count
/// (`core_steps`) does not see, and it reaches a plain limit of 100,000.
#[test]
fn the_limit_counts_reductions() {
    let config = crafted("whnf-200000");
    let (r, begun) = verdict(&config, Some((steps(100_000), FAST_LIMIT)));
    assert_eq!(r, Ok(()));
    assert!(begun[1] > 0, "the plain pass did not reach a limit of 100,000 steps");
    let (core, counted) = with_checker_stack(move || {
        test_export_file(Some(&config), |export| {
            let (_, d) = export.declars.last().unwrap();
            let crate::env::Declar::Theorem { val, .. } = d else { panic!("the last declaration is the theorem") };
            export.with_tc_and_declar(*d.info(), |tc| {
                let _plain = pass::begin(false, None, false);
                tc.check_declar_info(d).unwrap();
                let inferred = tc.infer(*val, crate::tc::InferFlag::Check);
                tc.assert_def_eq(inferred, d.info().ty);
                (tc.tc_cache.core_steps, pass::steps())
            })
        })
        .unwrap()
    });
    assert!(counted > 200_000, "the limit's count must grow with the reductions, it counted {counted}");
    assert!(core < 100, "core_steps should not see the reductions, it counted {core}");
}

/// A limit ends a pass by unwinding with `LimitReached`, and never by answering a comparison.
#[test]
fn a_limit_unwinds_with_its_own_payload() {
    let config = crafted("whnf-200000");
    let payload_is_limit = with_checker_stack(move || {
        test_export_file(Some(&config), |export| {
            let (_, d) = export.declars.last().unwrap();
            let _plain = pass::begin(false, Some(steps(1_000)), false);
            match catch_unwind(AssertUnwindSafe(|| export.check_declar_once(d))) {
                Ok(()) => panic!("a check of 600,000 steps ended inside a limit of 1,000"),
                Err(e) => e.is::<pass::LimitReached>(),
            }
        })
        .unwrap()
    });
    assert!(payload_is_limit);
}

/// The limit's other count, new terms, ends a pass too: with no step limit and a limit of 1,000 new terms, the
/// plain pass on `whnf-200000` reaches it and the fast pass runs.
#[test]
fn the_limit_counts_new_terms() {
    let terms_only = Limit { steps: u64::MAX, terms: 1_000 };
    let (r, begun) = verdict(&crafted("whnf-200000"), Some((terms_only, FAST_LIMIT)));
    assert_eq!(r, Ok(()));
    assert!(begun[1] > 0, "the plain pass did not reach a limit of 1,000 new terms");
}

/// Each pass starts from nothing: the fast pass does not carry the steps of the plain pass before it. `kclosure`'s
/// theorem reaches a plain limit of 50,000 steps; the fast pass alone needs fewer than its own limit here, so it
/// accepts. A count carried over from the plain pass would reach that limit and send the declaration to the third
/// pass, which refuses it.
#[test]
fn the_fast_pass_starts_from_nothing() {
    let config = crafted("kclosure");
    let probe = config.clone();
    let alone = with_checker_stack(move || {
        test_export_file(Some(&probe), |export| {
            let (_, d) = export.declars.last().unwrap();
            let _fast = pass::begin(true, None, true);
            export.check_declar_once(d);
            pass::steps()
        })
        .unwrap()
    });
    assert!(alone > 0, "the fast pass took no step on kclosure's theorem");
    let fast = steps(alone + 1_000);
    let (r, begun) = verdict(&config, Some((steps(50_000), fast)));
    assert_eq!(r, Ok(()), "the fast pass needs {alone} steps alone, yet did not accept inside {}", alone + 1_000);
    assert!(begun[1] > 0 && begun[2] == 0, "passes begun {begun:?}");
}

/// The driver's lines hold the declaration's position in the export and counts, and nothing of the export's text.
/// `evil_name` is `whnf-200000` with its theorem named `t`, a newline, `INJECTED LINE`, and a line like
/// nanoda's own success line: an export's names can hold any text. Past a forced limit the driver prints its lines;
/// with the digits taken out, each is one of its three fixed texts.
#[test]
fn the_driver_prints_no_text_of_the_export() {
    const LIMIT: &str = "nanoda: declaration : the plain pass reached its limit ( steps,  new terms); fast pass";
    const FAST: &str = "nanoda: declaration : accepted by the fast pass alone";
    const THIRD: &str = "nanoda: declaration : the fast pass reached its limit; plain pass without a limit";
    let config = crafted("evil_name");
    let (name, at, through_fast, through_third) = with_checker_stack(move || {
        let (name, at) = test_export_file(Some(&config), |export| {
            let (_, d) = export.declars.last().unwrap();
            (export.with_ctx(|ctx| format!("{:?}", ctx.debug_print(d.info().name))), export.declars.len() - 1)
        })
        .unwrap();
        let run = |plain: Limit, fast: Limit| {
            pass::said();
            let r = pass::with_limits(plain, fast, || {
                catch_unwind(AssertUnwindSafe(|| {
                    test_export_file(Some(&config), |export| {
                        for declar in export.declars.values() {
                            export.check_declar(declar);
                        }
                    })
                    .unwrap()
                }))
            });
            assert!(r.is_ok(), "the theorem must be accepted on every path");
            pass::said()
        };
        let through_fast = run(steps(100_000), FAST_LIMIT);
        let through_third = run(steps(100_000), steps(1));
        (name, at, through_fast, through_third)
    });
    // The control: the name as the checker prints it holds all of it, so a line that printed it would show it.
    for part in ["\nINJECTED LINE", "\nChecked 1 declarations with no errors"] {
        assert!(name.contains(part), "the crafted name {name:?} should hold {part:?}");
    }
    let shape = |line: &String| line.chars().filter(|c| !c.is_ascii_digit()).collect::<String>();
    let lines = [&through_fast[..], &through_third[..]].concat();
    assert_eq!(through_fast.iter().map(shape).collect::<Vec<_>>(), [LIMIT, FAST], "{through_fast:?}");
    assert_eq!(through_third.iter().map(shape).collect::<Vec<_>>(), [LIMIT, THIRD], "{through_third:?}");
    for line in &lines {
        assert!(line.starts_with(&format!("nanoda: declaration {at}: ")), "{line:?} must name the position {at}");
        assert!(!line.contains("INJECTED") && !line.contains('\n') && !line.contains("Checked"), "{line:?}");
    }
}

/// The answers of the repository's own exports do not depend on which path decides them: the plain pass alone,
/// the fast pass after a plain limit of 0, or the third pass after limits of 1 on both.
#[test]
fn every_path_gives_the_same_answers() {
    let configs = [
        "test_resources/Closure/honest.json",
        "test_resources/Closure/bad_recursor.json",
        "test_resources/Closure/switch_both.json",
        "test_resources/Closure/switch_off_by_one.json",
        "test_resources/Deep/deep.json",
        "test_resources/DefEqApp/heads_differ.json",
        "test_resources/DefEqApp/heads_differ_nat.json",
        "test_resources/DefEqCache/arrows.json",
        "test_resources/DefEqCache/arrows_bad.json",
        "test_resources/DefEqCache/arrows_by_rec.json",
        "test_resources/Let/decls.json",
        "test_resources/Let/positive.json",
        "test_resources/Let/shadow.json",
        "test_resources/Let/siblings.json",
        "test_resources/Let/value_type.json",
        "test_resources/ProjFromProp/config.json",
    ];
    let (mut fast_runs, mut third_runs) = (0, 0);
    for config in configs {
        let config = Path::new(config);
        let (reference, _) = verdict(config, None);
        let (through_fast, begun_fast) = verdict(config, Some((steps(0), FAST_LIMIT)));
        let (through_third, begun_third) = verdict(config, Some((steps(1), steps(1))));
        assert_eq!(reference.is_ok(), through_fast.is_ok(), "{config:?} through the fast pass");
        assert_eq!(reference.is_ok(), through_third.is_ok(), "{config:?} through the third pass");
        fast_runs += begun_fast[1];
        third_runs += begun_third[2];
    }
    assert!(fast_runs > 0 && third_runs > 0, "a path never ran, so this test says nothing about it");
}

/// The real limits are the ones the driver uses outside a test.
#[test]
fn the_real_limits_are_in_force_outside_a_test_override() {
    assert_eq!(pass::plain_limit(), PLAIN_LIMIT);
    assert_eq!(pass::fast_limit(), FAST_LIMIT);
    // A 1 GiB stack lasts about 70 million steps on the deepest shape we built (`FAST_LIMIT`); stay at half or less.
    assert!(FAST_LIMIT.steps <= 35_000_000, "the fast limit must stay well below where its stack can run out");
}
