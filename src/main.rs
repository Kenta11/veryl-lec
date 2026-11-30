use clap::Parser;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use veryl_lec::{Comparison, Options, Outcome, Source, Verdict};

#[derive(Parser)]
#[command(version, about)]
struct Cli {
    #[arg(value_name = "FILE", num_args = 0..=2, help = "Files to compare")]
    files: Vec<PathBuf>,

    #[arg(
        long,
        default_value_t = 60000,
        help = "Time limit per compare point in milliseconds (0 = none)"
    )]
    timeout: u64,
}

fn run(cli: &Cli) -> Result<Outcome, String> {
    match cli.files.as_slice() {
        [] => {
            let files = changed_files()?;
            if files.is_empty() {
                println!("No Veryl files changed since HEAD.");
                return Ok(Outcome::Equivalent);
            }
            let mut outcomes = Vec::new();
            for (k, file) in files.iter().enumerate() {
                if k > 0 {
                    println!("\n{}", "-".repeat(72));
                }
                let o = head_and_working(file)
                    .and_then(|(r, i)| compare(&options(cli), r, i))
                    .unwrap_or_else(|e| {
                        eprintln!("error: {e}");
                        Outcome::Unknown
                    });
                outcomes.push(o);
            }
            if files.len() > 1 {
                println!("\n{}", "=".repeat(72));
                println!("{}", summary(&outcomes));
            }
            Ok(outcomes.into_iter().max().unwrap_or(Outcome::Equivalent))
        }
        [file] => {
            let (r, i) = head_and_working(file)?;
            compare(&options(cli), r, i)
        }
        [reference, implementation] => {
            let r = Source::read(reference)?.excluding(implementation);
            let i = Source::read(implementation)?.excluding(reference);
            compare(&options(cli), r, i)
        }
        _ => unreachable!("clap limits the number of files"),
    }
}

fn options(cli: &Cli) -> Options {
    Options {
        timeout_ms: cli.timeout,
    }
}

fn summary(outcomes: &[Outcome]) -> String {
    let count = |o: Outcome| outcomes.iter().filter(|&&x| x == o).count();
    let mut parts = Vec::new();
    for (o, label) in [
        (Outcome::NotEquivalent, "NOT EQUIVALENT to HEAD"),
        (Outcome::Unknown, "could not be checked"),
        (Outcome::Equivalent, "equivalent to HEAD"),
    ] {
        let n = count(o);
        if n > 0 {
            parts.push(format!("{n} {label}"));
        }
    }
    format!("{} files: {}.", outcomes.len(), parts.join(", "))
}

fn compare(opts: &Options, r: Source, i: Source) -> Result<Outcome, String> {
    let (r_label, i_label) = (r.label().to_string(), i.label().to_string());
    let c = Comparison::new(r, i, opts.clone())?;
    println!("ref : {r_label} (module {})", c.ref_module());
    println!("impl: {i_label} (module {})", c.impl_module());
    if c.identical() {
        println!("note: the two sources are identical");
    }
    println!();

    let report = c.run()?;
    let name_width = report
        .points
        .iter()
        .filter_map(|p| match &p.verdict {
            Verdict::NotEquivalent(cex) => cex.inputs.iter().map(|(n, _)| n.len()).max(),
            _ => None,
        })
        .max()
        .unwrap_or(0);
    let (mut differ, mut unknown) = (0, 0);
    for p in &report.points {
        match &p.verdict {
            Verdict::Equivalent => println!("{}: EQUIVALENT", p.name),
            Verdict::Unknown => {
                unknown += 1;
                println!("{}: UNKNOWN (solver gave up)", p.name);
            }
            Verdict::NotEquivalent(cex) => {
                differ += 1;
                println!("{}: NOT EQUIVALENT", p.name);
                for (name, value) in &cex.inputs {
                    println!("    {name:name_width$} = {value}");
                }
                println!("    -> ref  {} = {}", p.name, cex.ref_value);
                println!("    -> impl {} = {}", p.name, cex.impl_value);
            }
        }
    }
    println!();
    let total = report.points.len();
    let points = if total == 1 {
        "1 compare point".to_string()
    } else {
        format!("{total} compare points")
    };
    match report.outcome() {
        Outcome::NotEquivalent => println!(
            "Result: NOT EQUIVALENT ({differ} of {points} {})",
            if differ == 1 { "differs" } else { "differ" }
        ),
        Outcome::Unknown => {
            println!("Result: UNKNOWN ({unknown} of {points} could not be decided)")
        }
        Outcome::Equivalent => println!("Result: EQUIVALENT ({points})"),
    }
    Ok(report.outcome())
}

fn git(dir: Option<&Path>, args: &[&str]) -> Result<Vec<u8>, String> {
    let mut cmd = Command::new("git");
    if let Some(d) = dir {
        cmd.arg("-C").arg(d);
    }
    let out = cmd
        .args(args)
        .output()
        .map_err(|e| format!("cannot run git: {e}"))?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).trim().to_string());
    }
    Ok(out.stdout)
}

fn head_and_working(file: &Path) -> Result<(Source, Source), String> {
    Ok((head(file)?, Source::read(file)?))
}

fn head(path: &Path) -> Result<Source, String> {
    let shown = path.display();
    let name = path
        .file_name()
        .ok_or_else(|| format!("{shown} is not a file"))?;
    let dir = match path.parent() {
        Some(d) if !d.as_os_str().is_empty() => d,
        _ => Path::new("."),
    };
    let spec = format!("HEAD:./{}", name.to_string_lossy());
    let code = git(Some(dir), &["show", &spec])
        .map_err(|e| format!("cannot read {shown} at HEAD: {e}"))?;
    let code = String::from_utf8(code).map_err(|_| format!("{shown} at HEAD is not UTF-8"))?;
    Ok(Source::new(path, code).with_label(format!("HEAD:{shown}")))
}

fn changed_files() -> Result<Vec<PathBuf>, String> {
    let git = |args: &[&str]| {
        git(None, args)
            .map(|o| String::from_utf8_lossy(&o).into_owned())
            .map_err(|e| format!("git {}: {e}", args.join(" ")))
    };
    let root = PathBuf::from(git(&["rev-parse", "--show-toplevel"])?.trim());
    let list = git(&[
        "diff",
        "--name-only",
        "-z",
        "--diff-filter=M",
        "HEAD",
        "--",
        ":(top)*.veryl",
    ])?;
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    Ok(list
        .split('\0')
        .filter(|l| !l.is_empty())
        .map(|l| {
            let abs = root.join(l);
            abs.strip_prefix(&cwd).map(Path::to_path_buf).unwrap_or(abs)
        })
        .collect())
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let outcome = run(&cli).unwrap_or_else(|e| {
        eprintln!("error: {e}");
        Outcome::Unknown
    });
    match outcome {
        Outcome::Equivalent => ExitCode::SUCCESS,
        Outcome::NotEquivalent => ExitCode::from(1),
        Outcome::Unknown => ExitCode::from(2),
    }
}
