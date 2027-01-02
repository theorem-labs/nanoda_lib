//! Declaration verdicts (declverdicts.rs): what a set records, its format, and the identity.
//!
//! `test_resources/declverdicts/ctl.ndjson` is a small export made for these tests: the check of `k : g = 5`
//! unfolds the proof of the theorem `h`, through `g := And.rec (fun _ _ => 5) h`, so it takes some steps.
//! `test_resources/declverdicts/quot.ndjson` is the export of `theorem T.t (a : Nat) : Quot.mk (fun (x y : Nat) =>
//! x = y) a = Quot.mk _ a := Quot.sound rfl`: it holds the quotient constants and Eq, which Quot.lift names.
use crate::tests::def_eq::with_checker_stack;
use crate::tests::util::test_export_file;
use crate::util::pass::{self, Limit, FAST_LIMIT};
use std::path::{Path, PathBuf};

/// A new directory for one call: tests run in parallel, and a file that two of them write at once can be read half
/// written.
fn own_dir() -> PathBuf {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("nanoda-declverdicts-{}-{}", std::process::id(), n));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn resource(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("test_resources/declverdicts").join(name)
}

/// A config for `export` in a new directory, with the fields of `extra` added.
fn config_for(export: &Path, extra: serde_json::Value) -> PathBuf {
    let dir = own_dir();
    let mut config = serde_json::json!({
        "export_file_path": export,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound", "ax"],
        "unpermitted_axiom_hard_error": false,
        "nat_extension": true,
        "string_extension": true,
    });
    if let (Some(c), Some(x)) = (config.as_object_mut(), extra.as_object()) {
        c.extend(x.clone());
    }
    let path = dir.join("config.json");
    std::fs::write(&path, config.to_string()).unwrap();
    path
}

fn config() -> PathBuf {
    config_for(&resource("ctl.ndjson"), serde_json::json!({}))
}

const fn steps(n: u64) -> Limit { Limit { steps: n, terms: u64::MAX } }

/// The weakening tests below set DECLVERDICTS_WEAKEN for a moment, and a controls build reads it while it computes
/// keys: the tests that compute keys hold this lock, so that they never see it set.
static ENV: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// A set records a declaration only when the plain pass with a limit decided it within half of each limit
/// (`ExportFile::check_declar`). This checks `k` of a freshly read `ctl.ndjson` once under `limits`, as the driver
/// does, then makes the driver's run (`declverdicts::run`, at the real limits) and reads the set it writes. The run
/// is in skip mode without a set, so every declaration is checked. Returns the passes begun in the first check,
/// whether the set holds `k`, the run's line and the set's path.
fn k_recorded_after(limits: Option<(Limit, Limit)>) -> ([u64; 3], bool, String, PathBuf) {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    let cfg = config();
    let path = cfg.with_file_name("run.set");
    with_checker_stack(move || {
        test_export_file(Some(&cfg), |export| {
            let keys = crate::declverdicts::keys_of(export).expect("ctl.ndjson must have keys");
            let k = keys.by_name["k"];
            let (_, dk) = export.declars.get_index(k).unwrap();
            pass::reset_begun();
            if let Some((plain, fast)) = limits {
                pass::with_limits(plain, fast, || export.check_declar(dk));
            }
            let begun = pass::begun();
            let out = path.to_str().unwrap();
            let report = crate::declverdicts::run(export, "skip", None, Some(out), "test-identity");
            let set = crate::declverdicts::AcceptedSet::read(out, "test-identity").expect("the run must write a set");
            (begun, set.a.contains(&keys.key_a[k]), report, path.clone())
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
            let k = crate::declverdicts::keys_of(export).expect("ctl.ndjson must have keys").by_name["k"];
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
    let (begun, held, report, _) = k_recorded_after(None);
    assert_eq!(begun, [0, 0, 0]);
    assert!(held, "at the real limits k must be recorded: {report}");
    // a plain limit of one step: the plain pass stops, and a later pass decides k
    let (begun, held, later, path) = k_recorded_after(Some((steps(1), FAST_LIMIT)));
    assert_eq!(begun[0], 1);
    assert!(begun[1] + begun[2] >= 1, "a later pass must have decided k: {begun:?}");
    assert!(!held, "a verdict of the fast pass or of the plain pass without a limit must not be recorded: {later}");
    // the report counts the declarations left out
    assert!(report.contains("not recorded 0,"), "{report}");
    assert!(later.contains("not recorded 1,"), "{later}");
    // and so does report.json beside the set, the file that trusted code reads
    let text = std::fs::read_to_string(path.with_file_name("report.json")).expect("the run must write report.json");
    let doc: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert_eq!((doc["not_recorded"].as_u64(), doc["verdict"].as_str(), doc["written"].as_bool()),
               (Some(1), Some("accepted"), Some(true)), "{text}");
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
        let (begun, held, report, _) = k_recorded_after(Some((limit, FAST_LIMIT)));
        assert_eq!(begun, [1, 0, 0], "{what}: the plain pass with the limit must decide k");
        assert_eq!(held, held_expected, "{what}: {s} steps, {t} terms: {report}");
    }
}

/// A set holds key A records only (format 3): every line is `a KEYA`, and a set with a `b` line, or of format 2, is
/// refused.
#[test]
fn a_set_holds_key_a_only() {
    let (_, held, report, path) = k_recorded_after(None);
    assert!(held, "{report}");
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
    std::env::set_var("DECLVERDICTS_WEAKEN", "block");
    let w = crate::declverdicts::weakened();
    std::env::remove_var("DECLVERDICTS_WEAKEN");
    assert_eq!(w, None);
}

/// The control of the test above: with the feature, the variable is read.
#[cfg(feature = "controls")]
#[test]
fn weakening_with_the_controls_feature() {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    std::env::set_var("DECLVERDICTS_WEAKEN", "block");
    let w = crate::declverdicts::weakened();
    std::env::remove_var("DECLVERDICTS_WEAKEN");
    assert_eq!(w.as_deref(), Some("block"));
}

/// The keys of `ctl.ndjson` under the caps `caps` (`declverdicts::TEST_CAPS`): key A of each declaration where it has
/// one of its own (none where it comes from this run's nonce), and the count of blocks past the caps.
fn ctl_keys(caps: (u64, u64)) -> (Vec<Option<crate::declverdicts::Dig>>, usize) {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    *crate::declverdicts::TEST_CAPS.lock().unwrap_or_else(|e| e.into_inner()) = Some(caps);
    let cfg = config();
    let r = with_checker_stack(move || {
        test_export_file(Some(&cfg), |export| {
            let k = crate::declverdicts::keys_of(export).expect("ctl.ndjson must have keys");
            let keys = (0..k.key_a.len()).map(|i| if k.from_nonce[i] { None } else { Some(k.key_a[i]) }).collect();
            (keys, k.capped)
        })
        .unwrap()
    });
    *crate::declverdicts::TEST_CAPS.lock().unwrap_or_else(|e| e.into_inner()) = None;
    r
}

/// An inductive block whose closures would digest more than BLOCK_CAP dependencies (its members times its dependencies
/// outside the block), or would take the sum over the blocks past BLOCKS_CAP, has no keys, and every other key stays
/// as it is. On ctl.ndjson, for each cap: the least cap with no block past it gives the keys of no caps at all; one
/// less leaves a block without keys.
#[test]
fn a_block_past_a_cap_has_no_keys() {
    use crate::declverdicts::{BLOCKS_CAP, BLOCK_CAP};
    let (all, capped) = ctl_keys((u64::MAX, u64::MAX));
    assert_eq!(capped, 0);
    assert_eq!(ctl_keys((BLOCK_CAP, BLOCKS_CAP)), (all.clone(), 0), "the real caps must change nothing on a small export");
    for (what, at) in [("BLOCK_CAP", (|c| (c, u64::MAX)) as fn(u64) -> (u64, u64)), ("BLOCKS_CAP", |c| (u64::MAX, c))] {
        let least = (0..100_000u64).find(|&c| ctl_keys(at(c)).1 == 0).expect("a cap with no block past it");
        assert!(least > 0, "{what}: ctl.ndjson must have a block with a dependency outside it");
        assert_eq!(ctl_keys(at(least)), (all.clone(), 0), "{what} {least}: the keys of no caps at all");
        let (keys, capped) = ctl_keys(at(least - 1));
        assert!(capped >= 1, "{what} {}: a block must be past the cap", least - 1);
        let lost = keys.iter().zip(&all).filter(|(k, a)| k.is_none() && a.is_some()).count();
        assert!(lost >= 2, "{what} {}: the members of the block past the cap must have no keys ({lost} lost)", least - 1);
        assert!(keys.iter().zip(&all).all(|(k, a)| k.is_none() || k == a), "{what}: every key left must stay as it is");
    }
}

/// Line `i` of an export names the inductive type `name` first.
fn inductive_line(lines: &[String], name: &str) -> usize {
    let mut names: std::collections::HashMap<u64, String> = std::collections::HashMap::new();
    for (i, l) in lines.iter().enumerate() {
        let v: serde_json::Value = serde_json::from_str(l).unwrap();
        if let Some(n) = v["in"].as_u64() {
            let (part, pre) = match (v.get("str"), v.get("num")) {
                (Some(s), _) => (s["str"].as_str().unwrap().to_string(), s["pre"].as_u64().unwrap()),
                (_, Some(s)) => (s["i"].to_string(), s["pre"].as_u64().unwrap()),
                _ => panic!("line {i}: a name line of another form"),
            };
            names.insert(n, if pre == 0 { part } else { format!("{}.{}", names[&pre], part) });
        }
        if v["inductive"]["types"][0]["name"].as_u64().is_some_and(|t| names[&t] == name) {
            return i;
        }
    }
    panic!("no inductive line of {name}")
}

/// A constant that the kernel reads by name (PRIMS) enters every key through the fingerprint of those constants. So
/// where one of them has no key (it names a constant without a declaration) or is a forward reference (its key would
/// come from this run's nonce), the export has no keys at all, and the reason says so. Quot.lift names Eq.
#[test]
fn a_kernel_constant_without_a_key_leaves_the_export_without_keys() {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    let lines: Vec<String> = std::fs::read_to_string(resource("quot.ndjson")).unwrap().lines().map(String::from).collect();
    let eq = inductive_line(&lines, "Eq");
    let mut no_eq = lines.clone();
    no_eq.remove(eq);
    let mut eq_last = no_eq.clone();
    eq_last.push(lines[eq].clone());
    for (what, text, want) in [
        ("the export as it is (the control)", lines, None),
        ("without Eq", no_eq, Some("the kernel constant Quot.lift has no key")),
        ("with Eq last", eq_last, Some("the kernel constant Quot.lift is a forward reference")),
    ] {
        let path = own_dir().join("quot.ndjson");
        std::fs::write(&path, text.join("\n") + "\n").unwrap();
        let cfg = config_for(&path, serde_json::json!({}));
        let got = with_checker_stack(move || {
            test_export_file(Some(&cfg), |export| crate::declverdicts::keys_of(export).err()).unwrap()
        });
        assert_eq!(got.as_deref(), want, "{what}");
    }
}

/// Runs ctl.ndjson once in shadow mode without a set (which writes the set), then in `mode` with that set (in skip
/// mode with the whole sample), where the check of `k` panics with `message` (`declverdicts::PLANT`). Returns the
/// second run's report.json.
fn k_stopped(mode: &str, message: &str) -> serde_json::Value {
    let _env = ENV.lock().unwrap_or_else(|e| e.into_inner());
    let cfg = config_for(&resource("ctl.ndjson"), serde_json::json!({"sample_seed": "5eed".repeat(16), "sample_percent": 100}));
    let (first, second) = (cfg.with_file_name("first.set"), cfg.with_file_name("second").join("x.set"));
    std::fs::create_dir_all(second.parent().unwrap()).unwrap();
    let (mode, message) = (mode.to_string(), message.to_string());
    with_checker_stack(move || {
        test_export_file(Some(&cfg), |export| {
            let (first, second) = (first.to_str().unwrap(), second.to_str().unwrap());
            crate::declverdicts::run(export, "shadow", None, Some(first), "test-identity");
            *crate::declverdicts::PLANT.lock().unwrap_or_else(|e| e.into_inner()) = Some(("k".into(), message));
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                crate::declverdicts::run(export, &mode, Some(first), Some(second), "test-identity")
            }));
            *crate::declverdicts::PLANT.lock().unwrap_or_else(|e| e.into_inner()) = None;
            assert!(r.is_err(), "the stopped check must end the run");
            let text = std::fs::read_to_string(Path::new(second).with_file_name("report.json")).unwrap();
            serde_json::from_str(&text).unwrap()
        })
        .unwrap()
    })
}

/// A check that stops on a limit of the runtime (a full table of expressions, an arithmetic overflow) says nothing
/// about the declaration: where the set holds its key, it is a rejection but no disagreement, in shadow mode and in
/// skip mode. The control: a refusal in its place is a disagreement.
#[test]
fn a_stop_on_a_limit_is_no_disagreement() {
    for mode in ["shadow", "skip"] {
        for (message, disagreements) in [
            ("index 2147483648 exceeds 31-bit capacity", 0),
            ("attempt to multiply with overflow", 0),
            ("declaration type mismatch (the control)", 1),
        ] {
            let doc = k_stopped(mode, message);
            let watched = if mode == "skip" { &doc["sampled"] } else { &doc["would_skip"] };
            assert!(watched.as_u64().is_some_and(|w| w >= 1), "{mode}, {message}: k must be watched: {doc}");
            assert_eq!((doc["rejected"].as_u64(), doc["disagreements"].as_u64(), doc["verdict"].as_str()),
                       (Some(1), Some(disagreements), Some("rejected")), "{mode}, {message}: {doc}");
        }
    }
}

/// `is_limit` takes only the whole message of a limit, from a `&str` or a `String` payload.
#[test]
fn a_limit_is_its_whole_message() {
    use crate::declverdicts::is_limit;
    type P = Box<dyn std::any::Any + Send>;
    let s = |t: &'static str| -> P { Box::new(t) };
    let o = |t: &str| -> P { Box::new(t.to_string()) };
    let cases: Vec<(P, bool)> = vec![
        (s("attempt to add with overflow"), true),
        (s("attempt to shift left with overflow"), true),
        (s("attempt to calculate the remainder with overflow"), true),
        (o("index 2147483648 exceeds 31-bit capacity"), true),
        (o("index 7 exceeds arena capacity"), true),
        (Box::new(crate::util::pass::LimitReached), true),
        (o("index  exceeds 31-bit capacity"), false),
        (o("index 7 exceeds 31-bit capacity\nx"), false),
        (o("x index 7 exceeds 31-bit capacity"), false),
        (s("attempt to add with overflow!"), false),
        (s("attempt to add a lot with overflow"), false),
        (o("declaration type mismatch"), false),
        (Box::new(7u32), false),
    ];
    for (i, (p, want)) in cases.iter().enumerate() {
        assert_eq!(is_limit(&**p), *want, "case {i}");
    }
}
