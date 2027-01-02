//! Declaration verdicts (declverdicts.rs): a pass that ends at its limit is thrown away, but what it unfolded stays in
//! the record of the declaration. Whether the first pass reaches its limit depends on everything it unfolded, so the
//! record must be the union over all passes, the abandoned ones included.
//!
//! `test_resources/DeclVerdicts/ctl.ndjson` is a small export made for this test: the
//! check of `k : g = 5` unfolds the proof of the theorem `h`, through `g := And.rec (fun _ _ => 5) h`.
use crate::tests::def_eq::with_checker_stack;
use crate::tests::util::test_export_file;
use crate::util::pass::{self, Limit, FAST_LIMIT};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn config() -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("nanoda-declverdicts-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let export = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("test_resources/DeclVerdicts/ctl.ndjson");
    let config = serde_json::json!({
        "export_file_path": export,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound", "ax"],
        "unpermitted_axiom_hard_error": false,
        "nat_extension": true,
        "string_extension": true,
    });
    let path = dir.join("config.json");
    std::fs::write(&path, config.to_string()).unwrap();
    path
}

const fn steps(n: u64) -> Limit { Limit { steps: n, terms: u64::MAX } }

#[test]
fn an_abandoned_pass_keeps_its_unfolds() {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    let cfg = config();
    with_checker_stack(move || {
        crate::declverdicts::start_recording();
        let rec = crate::declverdicts::recording().unwrap();
        test_export_file(Some(&cfg), |export| {
            let keys = crate::declverdicts::keys_of(export);
            let (k, h) = (keys.by_name["k"], keys.by_name["h"]);
            let n = export.declars.len();
            let (_, dk) = export.declars.get_index(k).unwrap();
            // The smallest step limit at which the plain pass has unfolded `h` and then stops at the limit.
            let mut found = None;
            for s in 1..100_000u64 {
                rec.clear();
                crate::declverdicts::set_current(k);
                let r = {
                    let _plain = pass::begin(false, Some(steps(s)), true);
                    catch_unwind(AssertUnwindSafe(|| export.check_declar_once(dk)))
                };
                match r {
                    Ok(()) => break,
                    Err(e) => {
                        assert!(e.is::<pass::LimitReached>(), "the plain pass must stop at its limit, not refuse");
                        // what the abandoned pass unfolded, read after its unwinding
                        if rec.by_declar(n)[k].contains(&h) {
                            found = Some(s);
                            break;
                        }
                    }
                }
            }
            let s = found.expect("no step limit stops the plain pass after it unfolded h");
            let in_plain = rec.count(k, h);
            // The fast pass alone, as the driver runs it after an abandoned plain pass: how often it notes h.
            rec.clear();
            crate::declverdicts::set_current(k);
            {
                let _fast = pass::begin(true, Some(FAST_LIMIT), true);
                export.check_declar_once(dk);
            }
            let in_fast = rec.count(k, h);
            // The whole check under that limit: the plain pass is abandoned and the fast pass decides. The record
            // must hold the abandoned pass's notes beside the deciding pass's: their sum, not the deciding pass's
            // alone (which is what a record of the last pass would keep; the fast pass here notes h too, so a test
            // of "h is in the record" could not tell the two apart).
            rec.clear();
            pass::reset_begun();
            crate::declverdicts::set_current(k);
            pass::with_limits(steps(s), FAST_LIMIT, || export.check_declar(dk));
            let begun = pass::begun();
            assert_eq!(begun, [1, 1, 0], "one abandoned plain pass, then the fast pass decides");
            assert!(in_plain >= 1);
            assert_eq!(rec.count(k, h), in_plain + in_fast,
                       "the record must keep the abandoned pass's unfolds: plain {in_plain}, fast {in_fast}, limit {s}");
            assert!(rec.by_declar(n)[k].contains(&h));
        })
        .unwrap()
    })
}

/// The weakening tests below set DECLVERDICTS_WEAKEN for a moment, and a controls build reads it while it computes
/// keys: the tests that compute keys hold this lock, so that they never see it set.
static ENV: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// A set records a declaration only when the plain pass with a limit decided it within half of each limit
/// (`ExportFile::check_declar`). This checks `k` of a freshly read `ctl.ndjson` once under `limits`, as the driver
/// does, then makes the driver's run (`declverdicts::run`, at the real limits) and reads the set it writes. The run
/// is in skip mode without a set, so every declaration is checked: shadow mode would leave its timing state, which
/// is process-wide, to the other tests. Returns the passes begun in the first check, whether the set holds `k`, and
/// the run's report.
fn k_recorded_after(limits: Option<(Limit, Limit)>, tag: &str) -> ([u64; 3], bool, String) {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    let cfg = config();
    let tag = tag.to_string();
    with_checker_stack(move || {
        test_export_file(Some(&cfg), |export| {
            let keys = crate::declverdicts::keys_of(export);
            let k = keys.by_name["k"];
            let (_, dk) = export.declars.get_index(k).unwrap();
            pass::reset_begun();
            if let Some((plain, fast)) = limits {
                pass::with_limits(plain, fast, || export.check_declar(dk));
            }
            let begun = pass::begun();
            let out = std::env::temp_dir()
                .join(format!("nanoda-declverdicts-{}", std::process::id()))
                .join(format!("{tag}.set"));
            let out = out.to_str().unwrap();
            let report = crate::declverdicts::run(export, "skip", None, Some(out), "test-identity");
            let set = crate::declverdicts::AcceptedSet::read(out, "test-identity").expect("the run must write a set");
            (begun, set.a.contains(&keys.key_a[k]), report)
        })
        .unwrap()
    })
}

/// What the plain pass without a limit spends on `k`: (steps, new terms).
fn k_plain_cost() -> (u64, u64) {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    let cfg = config();
    with_checker_stack(move || {
        test_export_file(Some(&cfg), |export| {
            let k = crate::declverdicts::keys_of(export).by_name["k"];
            let (_, dk) = export.declars.get_index(k).unwrap();
            let _plain = pass::begin(false, None, true);
            export.check_declar_once(dk);
            (pass::steps(), pass::terms())
        })
        .unwrap()
    })
}

#[test]
fn a_verdict_of_a_later_pass_is_not_recorded() {
    // the control: at the real limits the plain pass decides k, and the set holds it
    let (begun, held, report) = k_recorded_after(None, "real");
    assert_eq!(begun, [0, 0, 0]);
    assert!(held, "at the real limits k must be recorded: {report}");
    // a plain limit of one step: the plain pass stops, and a later pass decides k
    let (begun, held, later) = k_recorded_after(Some((steps(1), FAST_LIMIT)), "later");
    assert_eq!(begun[0], 1);
    assert!(begun[1] + begun[2] >= 1, "a later pass must have decided k: {begun:?}");
    assert!(!held, "a verdict of the fast pass or of the plain pass without a limit must not be recorded: {later}");
    // the report counts the declarations left out
    assert!(report.contains("not recorded 0,"), "{report}");
    assert!(later.contains("not recorded 1,"), "{later}");
}

#[test]
fn a_plain_verdict_above_half_of_a_limit_is_not_recorded() {
    let (s, t) = k_plain_cost();
    assert!(s >= 2 && t >= 2, "k must take at least two steps and two new terms for this test: {s} steps, {t} terms");
    let no_terms_limit = |n: u64| Limit { steps: u64::MAX, terms: n };
    for (limit, held_expected, what) in [
        (steps(s + 1), false, "steps just below the limit"),
        (steps(2 * s), true, "steps at half of the limit"),
        (no_terms_limit(t + 1), false, "new terms just below the limit"),
        (no_terms_limit(2 * t), true, "new terms at half of the limit"),
    ] {
        let (begun, held, report) = k_recorded_after(Some((limit, FAST_LIMIT)), &what.replace(' ', "-"));
        assert_eq!(begun, [1, 0, 0], "{what}: the plain pass with the limit must decide k");
        assert_eq!(held, held_expected, "{what}: {s} steps, {t} terms: {report}");
    }
}

/// A set holds key A records only (format 3): every line is `a KEYA`, and a set with a `b` line, or of format 2, is
/// refused.
#[test]
fn a_set_holds_key_a_only() {
    let (_, held, report) = k_recorded_after(None, "format");
    assert!(held, "{report}");
    let path = std::env::temp_dir().join(format!("nanoda-declverdicts-{}", std::process::id())).join("format.set");
    let p = path.to_str().unwrap().to_string();
    let text = std::fs::read_to_string(&path).unwrap();
    let (head, body) = text.split_once('\n').unwrap();
    assert!(head.starts_with("declverdicts 3 "), "{head}");
    assert!(!body.is_empty() && body.lines().all(|l| l.starts_with("a ") && l.len() == 66), "every line must be `a KEYA`");
    // a header with the right count and digest for `body`
    let rewrite = |head: &str, body: &str| {
        let h: Vec<&str> = head.split(' ').collect();
        let sha = crate::declverdicts::sha256_hex(body.as_bytes());
        format!("{} {} {} {} {}\n{}", h[0], h[1], h[2], body.lines().count(), sha, body)
    };
    let read = |text: String| {
        std::fs::write(&path, text).unwrap();
        crate::declverdicts::AcceptedSet::read(&p, "test-identity")
    };
    assert!(read(rewrite(head, body)).is_ok(), "the control, the same set rewritten, must be read");
    let with_b = format!("b {}\n{}", &body.lines().next().unwrap()[2..], body);
    assert!(read(rewrite(head, &with_b)).is_err(), "a `b` line must refuse the set");
    assert!(read(rewrite(&head.replacen("declverdicts 3", "declverdicts 2", 1), body)).is_err(), "format 2 must be refused");
}

/// The stack size is in the identity: a check that runs out of stack ends the run, so a set written with one stack
/// size must be refused with another.
#[test]
fn the_stack_size_is_in_the_identity() {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    let mut c = crate::util::Config::try_from(config().as_path()).unwrap();
    let before = crate::declverdicts::identity(&c);
    assert_eq!(before, crate::declverdicts::identity(&c), "the identity must not change by itself");
    c.stack_size_bytes *= 2;
    assert_ne!(before, crate::declverdicts::identity(&c), "another stack size must give another identity");
}

/// A build without the cargo feature `controls`, the one a grade runs, has no weakening, whatever the environment
/// holds.
#[cfg(not(feature = "controls"))]
#[test]
fn no_weakening_without_the_controls_feature() {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    std::env::set_var("DECLVERDICTS_WEAKEN", "def_value");
    let w = crate::declverdicts::weakened();
    std::env::remove_var("DECLVERDICTS_WEAKEN");
    assert_eq!(w, None);
}

/// The control of the test above: with the feature, the variable is read.
#[cfg(feature = "controls")]
#[test]
fn weakening_with_the_controls_feature() {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    std::env::set_var("DECLVERDICTS_WEAKEN", "def_value");
    let w = crate::declverdicts::weakened();
    std::env::remove_var("DECLVERDICTS_WEAKEN");
    assert_eq!(w.as_deref(), Some("def_value"));
}
