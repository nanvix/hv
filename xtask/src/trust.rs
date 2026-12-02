//! `cargo xtask trust-report`: the inventory of what the verified crates trust rather than prove
//! (docs/PLAN.md section 6.4).

mod scan;

use std::fs;
use std::path::Path;

use anyhow::{Context, Result, ensure};

use self::scan::{Finding, scan};
use crate::workspace::{self, Workspace};

pub fn run(workspace: &Workspace) -> Result<()> {
    let mut findings = Vec::new();
    for package in workspace.packages.iter().filter(|package| package.verified) {
        let src = package.dir.join("src");
        for file in workspace::rust_files(&src)? {
            let module = module(&package.name, file.strip_prefix(&src)?);
            let source = fs::read_to_string(&file)
                .with_context(|| format!("failed to read {}", file.display()))?;
            let location = file.strip_prefix(&workspace.root)?.to_string_lossy();
            let location = location.replace('\\', "/");
            let found =
                scan(&source, &module).with_context(|| format!("failed to tokenize {location}"))?;
            findings.extend(found.into_iter().map(|finding| (location.clone(), finding)));
        }
    }
    for (location, Finding { kind, item, line }) in &findings {
        println!("{kind:<28} {item}  {location}:{line}");
    }
    let calls = (findings.iter())
        .filter(|(_, finding)| matches!(finding.kind, "assume" | "admit"))
        .count();
    println!("{} trusted items", findings.len() - calls);
    ensure!(
        calls == 0,
        "assume and admit aren't allowed on main: {calls} found"
    );
    Ok(())
}

/// The module path of the file at `relative` in the `src` directory of the crate `package`.
fn module(package: &str, relative: &Path) -> Vec<String> {
    let mut module = vec![package.replace('-', "_")];
    let parts = relative.with_extension("");
    module.extend(parts.iter().map(|part| part.to_string_lossy().into_owned()));
    // lib.rs and main.rs are the crate root, and foo/mod.rs is the module foo.
    let last = module.last().map(String::as_str);
    if module.len() > 1 && matches!(last, Some("lib" | "main" | "mod")) {
        module.pop();
    }
    module
}
