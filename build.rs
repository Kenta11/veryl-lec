use std::fmt::Write;
use std::fs;
use std::path::Path;

fn dirs(path: &Path) -> Vec<String> {
    let mut v: Vec<String> = fs::read_dir(path)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.path().is_dir())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    v.sort();
    v
}

fn ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

fn main() {
    println!("cargo:rerun-if-changed=tests/cases");
    let root = Path::new("tests/cases");
    let mut out = String::new();
    for kind in dirs(root) {
        for case in dirs(&root.join(&kind)) {
            let name = format!("{}_{}", ident(&kind), ident(&case));
            writeln!(
                out,
                "#[test]\nfn {name}() {{\n    check({kind:?}, {case:?});\n}}"
            )
            .unwrap();
        }
    }
    let dest = Path::new(&std::env::var("OUT_DIR").unwrap()).join("cases.rs");
    fs::write(dest, out).unwrap();
}
