use std::path::PathBuf;
use std::process::Command;

fn case(path: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/cases/{path}"))
}

fn copy_contents(from: impl AsRef<std::path::Path>, to: impl AsRef<std::path::Path>) {
    std::fs::write(to, std::fs::read(from).unwrap()).unwrap();
}

fn run_args(args: &[&std::ffi::OsStr]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_veryl-lec"))
        .args(args)
        .output()
        .unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.code().unwrap(), text)
}

fn git_repo(test: &str, committed: &str, working: &str) -> PathBuf {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    let git = |args: &[&str]| {
        let ok = Command::new("git")
            .arg("-C")
            .arg(&root)
            .args(["-c", "user.name=test", "-c", "user.email=test@example.com"])
            .args(args)
            .output()
            .unwrap()
            .status
            .success();
        assert!(ok, "git {args:?} failed");
    };
    let file = root.join("src/dut.veryl");
    git(&["init", "-q"]);
    copy_contents(case(committed), &file);
    git(&["add", "."]);
    git(&["commit", "-q", "-m", "init"]);
    copy_contents(case(working), &file);
    file
}

#[test]
fn git_equivalent_change() {
    let file = git_repo(
        "git_equivalent_change",
        "equivalent/full_adder/ref.veryl",
        "equivalent/full_adder/impl.veryl",
    );
    let (code, text) = run_args(&[file.as_os_str()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ref : HEAD:"), "{text}");
}

#[test]
fn git_breaking_change() {
    let file = git_repo(
        "git_breaking_change",
        "not_equivalent/mux/ref.veryl",
        "not_equivalent/mux/impl.veryl",
    );
    let (code, text) = run_args(&[file.as_os_str()]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("y: NOT EQUIVALENT"), "{text}");
}

#[test]
fn git_unchanged_file() {
    let file = git_repo(
        "git_unchanged_file",
        "equivalent/mux/ref.veryl",
        "equivalent/mux/ref.veryl",
    );
    let (code, text) = run_args(&[file.as_os_str()]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("identical"), "{text}");
}

#[test]
fn git_untracked_file() {
    let file = git_repo(
        "git_untracked_file",
        "equivalent/mux/ref.veryl",
        "equivalent/mux/ref.veryl",
    );
    let new = file.with_file_name("new.veryl");
    copy_contents(case("equivalent/mux/impl.veryl"), &new);
    let (code, text) = run_args(&[new.as_os_str()]);
    assert_eq!(code, 2, "{text}");
    assert!(text.contains("at HEAD"), "{text}");
}
fn project(test: &str) -> PathBuf {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    let write = |path: &str, text: &str| std::fs::write(root.join(path), text).unwrap();
    write(
        "Veryl.toml",
        "[project]\nname = \"prj\"\nversion = \"0.1.0\"\n[build]\nsources = [\"src\"]\ntarget = {type = \"directory\", path = \"target\"}\n",
    );
    write(
        "src/alu_pkg.veryl",
        r#"package alu_pkg {
    const WIDTH: u32 = 8;
    function sat_add (a: input logic<WIDTH>, b: input logic<WIDTH>) -> logic<WIDTH> {
        var s: logic<WIDTH + 1>;
        s = {1'b0, a} + {1'b0, b};
        return if s[WIDTH] ? '1 : s[WIDTH - 1:0];
    }
}
"#,
    );
    write(
        "src/alu.veryl",
        r#"module alu (
    a  : input  logic<alu_pkg::WIDTH>,
    b  : input  logic<alu_pkg::WIDTH>,
    sat: input  logic,
    y  : output logic<alu_pkg::WIDTH>,
) {
    assign y = if sat ? alu_pkg::sat_add(a, b) : a + b;
}
"#,
    );
    write(
        "src/top.veryl",
        r#"module top (
    a: input  logic<8>,
    b: input  logic<8>,
    y: output logic<8>,
) {
    inst u: alu (a, b, sat: 1'b1, y);
}
"#,
    );
    let git = |args: &[&str]| {
        let ok = Command::new("git")
            .arg("-C")
            .arg(&root)
            .args(["-c", "user.name=test", "-c", "user.email=test@example.com"])
            .args(args)
            .output()
            .unwrap()
            .status
            .success();
        assert!(ok, "git {args:?} failed");
    };
    git(&["init", "-q"]);
    git(&["add", "."]);
    git(&["commit", "-q", "-m", "init"]);
    root
}

fn run_in(dir: &std::path::Path, args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_veryl-lec"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.code().unwrap(), text)
}

const ALU_REWRITTEN: &str = r#"module alu (
    a  : input  logic<alu_pkg::WIDTH>,
    b  : input  logic<alu_pkg::WIDTH>,
    sat: input  logic,
    y  : output logic<alu_pkg::WIDTH>,
) {
    var s: logic<alu_pkg::WIDTH + 1>;
    assign s = a + b;
    assign y = if sat && s[alu_pkg::WIDTH] ? 8'hff : s[7:0];
}
"#;

#[test]
fn project_git_mode_without_arguments() {
    let root = project("project_git_mode_without_arguments");
    let (code, text) = run_in(&root, &[]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("No Veryl files changed"), "{text}");

    std::fs::write(root.join("src/alu.veryl"), ALU_REWRITTEN).unwrap();
    let (code, text) = run_in(&root, &[]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("ref : HEAD:src/alu.veryl"), "{text}");
    std::fs::write(
        root.join("src/alu.veryl"),
        ALU_REWRITTEN.replace("sat && s[alu_pkg::WIDTH]", "1'b0"),
    )
    .unwrap();
    let (code, text) = run_in(&root, &[]);
    assert_eq!(code, 1, "{text}");
}

#[test]
fn project_files_with_the_same_module_name() {
    let root = project("project_files_with_the_same_module_name");
    std::fs::write(root.join("src/alu_v2.veryl"), ALU_REWRITTEN).unwrap();
    let (code, text) = run_in(&root, &["src/alu.veryl", "src/alu_v2.veryl"]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn project_instance_of_a_changed_module() {
    let root = project("project_instance_of_a_changed_module");
    std::fs::write(root.join("src/alu.veryl"), ALU_REWRITTEN).unwrap();
    let (code, text) = run_in(&root, &["src/top.veryl"]);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("identical"), "{text}");
}

#[test]
fn git_mode_finds_every_changed_file() {
    let root = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("git_mode_finds_every_changed_file");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::create_dir_all(root.join("sub")).unwrap();
    let git = |args: &[&str]| {
        let ok = Command::new("git")
            .arg("-C")
            .arg(&root)
            .args(["-c", "user.name=test", "-c", "user.email=test@example.com"])
            .args(args)
            .output()
            .unwrap()
            .status
            .success();
        assert!(ok, "git {args:?} failed");
    };
    let files = [
        ("src/mux.veryl", "not_equivalent/mux"),
        ("src/日本語.veryl", "equivalent/full_adder"),
        ("src/broken.veryl", "equivalent/counter"),
    ];
    for (file, dir) in files {
        copy_contents(case(&format!("{dir}/ref.veryl")), root.join(file));
    }
    git(&["init", "-q"]);
    git(&["add", "."]);
    git(&["commit", "-q", "-m", "init"]);
    for (file, dir) in &files[..2] {
        copy_contents(case(&format!("{dir}/impl.veryl")), root.join(file));
    }
    std::fs::write(root.join("src/broken.veryl"), "module broken {").unwrap();

    let (code, text) = run_in(&root.join("sub"), &[]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("y: NOT EQUIVALENT"), "{text}");
    assert!(text.contains("日本語.veryl (module full_adder)"), "{text}");
    assert!(
        text.contains(
            "3 files: 1 NOT EQUIVALENT to HEAD, 1 could not be checked, 1 equivalent to HEAD."
        ),
        "{text}"
    );
}
