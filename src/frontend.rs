use crate::design::Design;
use crate::lower::{LowerConfig, lower_module};
use std::path::{Path, PathBuf};
use veryl_analyzer::ir::{Component, Declaration, Ir};
use veryl_analyzer::{Analyzer, AnalyzerError, Context, attribute_table, symbol_table};
use veryl_metadata::Metadata;
use veryl_metadata::{ClockType, ResetType};
use veryl_parser::Parser;
use veryl_parser::resource_table;
use veryl_parser::veryl_token::TokenSource;

const STACK_SIZE: usize = 256 * 1024 * 1024;

#[derive(Clone)]
pub struct Source {
    path: PathBuf,
    label: String,
    code: String,
    exclude: Option<PathBuf>,
}

impl Source {
    pub fn new(path: &Path, code: String) -> Self {
        Self {
            path: path.to_path_buf(),
            label: path.display().to_string(),
            code,
            exclude: None,
        }
    }

    pub fn read(path: &Path) -> Result<Self, String> {
        let code = std::fs::read_to_string(path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        Ok(Self::new(path, code))
    }

    pub fn with_label(mut self, label: String) -> Self {
        self.label = label;
        self
    }

    pub fn excluding(mut self, path: &Path) -> Self {
        self.exclude = Some(path.to_path_buf());
        self
    }

    pub fn label(&self) -> &str {
        &self.label
    }

    pub fn code(&self) -> &str {
        &self.code
    }
}

fn parent_dir(path: &Path) -> &Path {
    match path.parent() {
        Some(d) if !d.as_os_str().is_empty() => d,
        _ => Path::new("."),
    }
}

pub fn with_stack<T: Send>(f: impl FnOnce() -> Result<T, String> + Send) -> Result<T, String> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(STACK_SIZE)
            .spawn_scoped(scope, f)
            .map_err(|e| e.to_string())?
            .join()
            .map_err(|_| "veryl-lec panicked".to_string())?
    })
}

pub fn load(src: Source) -> Result<Design, String> {
    with_stack(move || {
        let mut design = analyze(&src)?;
        crate::xprop::add_masks(&mut design);
        Ok(design)
    })
}

struct Unit {
    prj: String,
    path: PathBuf,
    code: String,
}

fn units(src: &Source) -> Result<(Metadata, Vec<Unit>), String> {
    let standalone = || -> Result<(Metadata, Vec<Unit>), String> {
        let metadata = Metadata::create_default("prj").map_err(|e| e.to_string())?;
        let unit = Unit {
            prj: "prj".into(),
            path: src.path.clone(),
            code: src.code.clone(),
        };
        Ok((metadata, vec![unit]))
    };

    let Ok(toml) = Metadata::search_from(parent_dir(&src.path)) else {
        return standalone();
    };
    let mut metadata = Metadata::load(&toml).map_err(|e| format!("{}: {e}", toml.display()))?;
    let paths = metadata
        .paths::<PathBuf>(&[], true, true)
        .map_err(|e| format!("{}: {e}", toml.display()))?;

    let target = canonical(&src.path);
    let exclude = src.exclude.as_deref().map(canonical);
    let mut found = false;
    let mut units = Vec::new();
    for p in paths {
        let path = canonical(&p.src);
        if Some(&path) == exclude.as_ref() {
            continue;
        }
        let code = if path == target {
            found = true;
            src.code.clone()
        } else {
            std::fs::read_to_string(&p.src)
                .map_err(|e| format!("cannot read {}: {e}", p.src.display()))?
        };
        units.push(Unit {
            prj: p.prj,
            path: p.src,
            code,
        });
    }
    if !found {
        return standalone();
    }
    Ok((metadata, units))
}

fn canonical(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn render(errors: &[AnalyzerError]) -> Option<String> {
    let mut out = String::new();
    let handler =
        miette::GraphicalReportHandler::new_themed(miette::GraphicalTheme::unicode_nocolor())
            .with_links(false);
    for e in errors.iter().filter(|e| e.is_error()) {
        if handler.render_report(&mut out, e).is_err() {
            out.push_str(&format!("{e}\n"));
        }
    }
    (!out.is_empty()).then_some(out)
}

fn analyze(src: &Source) -> Result<Design, String> {
    symbol_table::clear();
    attribute_table::clear();

    let (metadata, units) = units(src)?;
    let analyzer = Analyzer::new(&metadata);

    let mut parsed = Vec::new();
    let mut errors = vec![];
    for u in &units {
        let parser = Parser::parse(&u.code, &u.path).map_err(|e| {
            let mut out = String::new();
            let handler = miette::GraphicalReportHandler::new_themed(
                miette::GraphicalTheme::unicode_nocolor(),
            )
            .with_links(false);
            if handler.render_report(&mut out, &e).is_err() {
                out = e.to_string();
            }
            format!("{}: syntax error\n{out}", label_of(src, &u.path))
        })?;
        errors.append(&mut analyzer.analyze_pass1(&u.prj, &parser.veryl));
        parsed.push(parser);
    }
    errors.append(&mut Analyzer::analyze_post_pass1());
    if let Some(msg) = render(&errors) {
        return Err(format!("{}: analysis failed\n{msg}", src.label));
    }

    let mut context = Context::default();
    let mut ir = Ir::default();
    for (u, parser) in units.iter().zip(&parsed) {
        context.set_project_name(&u.prj);
        errors.append(&mut analyzer.analyze_pass2(&parser.veryl, &mut context, Some(&mut ir)));
    }
    errors.append(&mut Analyzer::analyze_post_pass2(&ir));
    if let Some(msg) = render(&errors) {
        return Err(format!("{}: analysis failed\n{msg}", src.label));
    }

    if std::env::var_os("VERYL_LEC_DUMP_IR").is_some() {
        eprintln!("--- IR of {} ---\n{ir}", src.label);
    }

    let target = canonical(&src.path);
    let modules: Vec<_> = ir
        .components
        .iter()
        .filter_map(|c| match c {
            Component::Module(m) => Some(m),
            _ => None,
        })
        .filter(|m| match m.token.beg.source {
            TokenSource::File { path, .. } => {
                resource_table::get_path_value(path).is_some_and(|p| canonical(&p) == target)
            }
            _ => false,
        })
        .collect();
    let defaults: Vec<_> = modules
        .iter()
        .copied()
        .filter(|m| {
            m.signature.parameters.is_empty()
                && m.signature.generic_parameters.is_empty()
                && m.signature.modport_signatures.is_empty()
        })
        .collect();
    let modules = if defaults.is_empty() {
        modules
    } else {
        defaults
    };
    let stem = src
        .path
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned());
    let named: Vec<_> = modules
        .iter()
        .copied()
        .filter(|m| Some(m.name.to_string()) == stem)
        .collect();
    let instantiated: Vec<_> = modules
        .iter()
        .flat_map(|m| &m.declarations)
        .filter_map(|d| match d {
            Declaration::Inst(inst) => match inst.component.as_ref() {
                Component::Module(c) => Some(c.name),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let tops: Vec<_> = modules
        .iter()
        .copied()
        .filter(|m| !instantiated.contains(&m.name))
        .collect();
    let module = match (modules.as_slice(), named.as_slice(), tops.as_slice()) {
        ([m], _, _) | (_, [m], _) | (_, [], [m]) => *m,
        ([], _, _) => return Err(format!("{}: no module found", src.label)),
        _ => {
            return Err(format!(
                "{}: {} modules found and none is named `{}`",
                src.label,
                modules.len(),
                stem.unwrap_or_default()
            ));
        }
    };
    let config = LowerConfig {
        reset_high: matches!(
            metadata.build.reset_type,
            ResetType::AsyncHigh | ResetType::SyncHigh
        ),
        reset_sync: matches!(
            metadata.build.reset_type,
            ResetType::SyncHigh | ResetType::SyncLow
        ),
        clock_negedge: matches!(metadata.build.clock_type, ClockType::NegEdge),
    };
    let design = lower_module(module, config).map_err(|e| {
        let t = e.token;
        format!(
            "{}:{}:{}: {}",
            token_file(src, &t),
            t.beg.line,
            t.beg.column,
            e.msg
        )
    })?;
    Ok(design)
}

fn token_file(src: &Source, token: &veryl_parser::token_range::TokenRange) -> String {
    match token.beg.source {
        TokenSource::File { path, .. } => match resource_table::get_path_value(path) {
            Some(p) => label_of(src, &p),
            None => src.label.clone(),
        },
        _ => src.label.clone(),
    }
}

fn label_of(src: &Source, path: &Path) -> String {
    if canonical(path) == canonical(&src.path) {
        src.label.clone()
    } else {
        path.display().to_string()
    }
}
