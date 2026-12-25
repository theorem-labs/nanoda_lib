use nanoda_lib::util::Config;
use std::error::Error;
use std::fs::File;
use std::path::Path;
use std::process::{Command, ExitCode, Stdio};

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let path = args.next();
    if path.as_deref() == Some("--report-rejections-version") && args.next().is_none() {
        println!("2");
        return ExitCode::SUCCESS;
    }
    let report = args.next().as_deref() == Some("--report-rejections");
    let out = match path.as_deref() {
        None => Err(Box::from("This program expects a path to a configuration file.")),
        Some("-h" | "--help") => {
            println!("{HELP_LONG}");
            return ExitCode::SUCCESS;
        }
        Some(p) if report => return match report_rejections(Path::new(p), args.collect()) {
            Ok(false) => ExitCode::SUCCESS,
            Ok(true) => ExitCode::from(1),
            Err(e) => {
                eprintln!("Error: {e}\n\n{HELP_SHORT}");
                ExitCode::from(2)
            }
        },
        Some(p) => use_config(Path::new(p)),
    };
    match out {
        Ok(msg) => {
            if let Some(msg) = msg {
                println!("{msg}");
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("Error: {e}\n\n{HELP_SHORT}");
            ExitCode::FAILURE
        }
    }
}

fn report_rejections(config_path: &Path, args: Vec<String>) -> Result<bool, Box<dyn Error>> {
    let (request, fail_fast) = match args.as_slice() {
        [request] => (request, false),
        [request, flag] if flag == "--fail-fast" => (request, true),
        _ => return Err("expected a target list file and optional --fail-fast".into()),
    };
    let targets: Vec<String> = serde_json::from_reader(File::open(request)?)?;
    let config = Config::try_from(config_path)?;
    let mut digest = Command::new("sha256sum").arg("-")
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
    let export = config.to_export_file_with_header(digest.stdin.take().expect("piped stdin"));
    let digest = digest.wait_with_output()?;
    let (export, _) = export?;
    if !digest.status.success() {
        return Err(format!("sha256sum failed ({})", digest.status).into());
    }
    let output = std::str::from_utf8(&digest.stdout)?;
    let sum = output.split_ascii_whitespace().next().unwrap_or_default();
    if sum.len() != 64 || !sum.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) {
        return Err("invalid SHA-256 digest".into());
    }
    let report = export.check_targets(&targets, fail_fast)?;
    println!("{}", serde_json::json!({
        "export_sha256": sum,
        "targets": report.targets,
        "rejections": report.rejections,
    }));
    Ok(!report.rejections.is_empty())
}

// Returns an optional success message.
fn use_config(config_path: &Path) -> Result<Option<String>, Box<dyn Error>> {
    let cfg = Config::try_from(config_path)?;
    // Make sure the target pretty printer destination is accessible before doing any real work.
    let mut pp_destination = cfg.get_pp_destination()?;
    let (export_file, skipped_axioms) = cfg.to_export_file()?;
    // Check the environment
    export_file.check_all_declars();
    // Pretty print as necessary
    let pp_errs = export_file.pp_selected_declars(pp_destination.as_mut());
    if export_file.config.print_success_message {
        if pp_errs.is_empty() {
            if skipped_axioms.is_empty() {
                Ok(Some(format!("Checked {} declarations with no errors", export_file.declars.len())))
            } else {
                Ok(Some(format!("Checked {} declarations with no errors, skipping exported but unpermitted axioms {:?}",
                export_file.declars.len(), skipped_axioms)))
            }
        } else {
            Ok(Some(format!(
                "Checked {} declarations with no typechecker errors, {} pretty printer errors: {:#?}",
                export_file.declars.len(),
                pp_errs.len(),
                pp_errs
            )))
        }
    } else if skipped_axioms.is_empty() {
        Ok(None)
    } else {
        Ok(Some(format!("Skipped exported but unpermitted axioms {:?}", skipped_axioms)))
    }
}


const HELP_SHORT: &str = "run with `-h` or `--help` for help";
const HELP_LONG: &str = concat!(
    "nanoda_bin",
    " ",
    env!("CARGO_PKG_VERSION"),
    "\n\n",
    env!("CARGO_PKG_DESCRIPTION"),
    "\n\n",
    "get more help at ",
    env!("CARGO_PKG_REPOSITORY"),
    "\n\n",
    include_str!("../README.md")
);
