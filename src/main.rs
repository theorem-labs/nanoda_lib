use nanoda_lib::util::Config;
use std::error::Error;
use std::path::Path;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args = std::env::args().skip(1);
    let path = args.next();
    let report = args.next().as_deref() == Some("--report-rejections");
    let out = match path.as_deref() {
        None => Err(Box::from("This program expects a path to a configuration file.")),
        Some("-h" | "--help") => {
            println!("{HELP_LONG}");
            return ExitCode::SUCCESS;
        }
        Some(p) if report => return match report_rejections(Path::new(p)) {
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

fn report_rejections(config_path: &Path) -> Result<bool, Box<dyn Error>> {
    let config = Config::try_from(config_path)?;
    let (export, _) = config.to_export_file_with_header()?;
    let failed = export.rejected_declarations().map_err(|e| format!("Invalid export: {e}"))?;
    let rejected = !failed.is_empty();
    println!("{}", serde_json::json!({ "failed": failed }));
    Ok(rejected)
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
