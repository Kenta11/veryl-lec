use std::path::PathBuf;
use veryl_lec::{Comparison, Options, Outcome, Source};

include!(concat!(env!("OUT_DIR"), "/cases.rs"));

fn check(kind: &str, case: &str) {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/cases")
        .join(kind)
        .join(case);
    let read = |f: &str| Source::read(&dir.join(f)).unwrap();
    let result = Comparison::new(read("ref.veryl"), read("impl.veryl"), Options::default())
        .and_then(|c| c.run());
    match kind {
        "equivalent" | "not_equivalent" => {
            let want = if kind == "equivalent" {
                Outcome::Equivalent
            } else {
                Outcome::NotEquivalent
            };
            let report = result.unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(report.outcome(), want, "{report:#?}");
        }
        "error" => {
            let want = std::fs::read_to_string(dir.join("error.txt")).unwrap();
            match result {
                Ok(report) => panic!("expected an error, got {report:#?}"),
                Err(e) => assert!(e.contains(want.trim()), "expected `{}`:\n{e}", want.trim()),
            }
        }
        _ => panic!("unknown kind of test case: {kind}"),
    }
}
