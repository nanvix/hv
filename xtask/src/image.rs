//! `cargo xtask image`: the ESP for the bare-metal test machine's USB stick (docs/PLAN.md
//! section 4.2). hv.toml, the root kernel, and the initramfs join it in later todos.

use std::fs;

use anyhow::{Context, Result};

use crate::workspace::Workspace;
use crate::{build, esp};

pub fn run(workspace: &Workspace, args: &build::Args) -> Result<()> {
    let images = build::build(workspace, args.release, &[])?;
    let mut files = esp::hv_files(&images, "hvloader")?;
    // hvloader also gets the path that a firmware boot entry names.
    let loader = files[0].1.clone();
    files.push(("EFI/hv/hvloader.efi".to_owned(), loader));
    let dir = workspace.root.join("target").join("images");
    fs::create_dir_all(&dir).with_context(|| format!("failed to create {}", dir.display()))?;
    let path = dir.join("esp.img");
    let image = esp::build(&files)?;
    fs::write(&path, image).with_context(|| format!("failed to write {}", path.display()))?;
    println!("{}", path.display());
    Ok(())
}
