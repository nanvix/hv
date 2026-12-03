//! `cargo xtask image usb`: the bare-metal test machine's USB image (docs/PLAN.md sections 4.9 and
//! 9.4; docs/bare-metal.md). It's the root disk that `cargo xtask images` builds with the Image
//! Customizer, with an ESP that boots hv in place of the disk's own.

use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};

use crate::esp::RootBoot;
use crate::workspace::Workspace;
use crate::{build, docker, esp, gpt};

#[derive(clap::Args)]
pub struct Args {
    #[command(subcommand)]
    image: Image,
}

#[derive(clap::Subcommand)]
enum Image {
    /// The USB image, target/images/usb.raw: target/images/root.raw (from `cargo xtask images`)
    /// with an ESP that boots hv, which boots the disk's kernel as its root
    Usb(Usb),
}

#[derive(clap::Args)]
struct Usb {
    #[command(flatten)]
    build: build::Args,
    /// Also log root in on tty1, the display's console, without a password, for a test machine
    /// without a serial port. For test labs only (docs/bare-metal.md)
    #[arg(long)]
    autologin_tty1: bool,
    /// Also authorize the OpenSSH public keys in FILE (a .pub file) for root. For test labs only
    /// (docs/bare-metal.md)
    #[arg(long, value_name = "FILE")]
    ssh_key: Option<PathBuf>,
}

/// The name, in target/images, under which the build container gets `--ssh-key`'s keys.
const STAGED_KEYS: &str = "usb.authorized_keys";

pub fn run(workspace: &Workspace, args: &Args) -> Result<()> {
    match &args.image {
        Image::Usb(args) => usb(workspace, args),
    }
}

/// Writes target/images/usb.raw.
fn usb(workspace: &Workspace, args: &Usb) -> Result<()> {
    let dir = workspace.root.join("target").join("images");
    let root = dir.join("root.raw");
    ensure!(
        root.is_file(),
        "{} is missing: cargo xtask images builds it",
        root.display()
    );
    let keys = match &args.ssh_key {
        Some(path) => {
            let text = fs::read_to_string(path)
                .with_context(|| format!("failed to read {}", path.display()))?;
            Some(public_keys(&text).with_context(|| format!("{}", path.display()))?)
        }
        None => None,
    };
    let boot = RootBoot::read(&dir.join("root-boot"))?;
    let toml = hv_toml(&boot.cmdline)?;
    let images = build::build(workspace, args.build.release, &[])?;
    let mut files = esp::hv_files(&images, "hvloader")?;
    // hvloader also gets the path that a firmware boot entry names.
    let loader = files[0].1.clone();
    files.push(("EFI/hv/hvloader.efi".to_owned(), loader));
    files.extend(boot.files(toml));
    let path = dir.join("usb.raw");
    write_usb(&path, &esp::build(&files)?, &root, |image| {
        test_lab(workspace, image, args.autologin_tty1, keys.as_deref())
    })?;
    println!("{}", path.display());
    Ok(())
}

/// Applies the test-lab options to the root partition of `image`, which is in target/images:
/// docker/scripts/usb.sh edits it in the build container.
fn test_lab(
    workspace: &Workspace,
    image: &Path,
    autologin: bool,
    keys: Option<&str>,
) -> Result<()> {
    if !autologin && keys.is_none() {
        return Ok(());
    }
    let name = image
        .file_name()
        .and_then(|name| name.to_str())
        .context("the image's name isn't UTF-8")?;
    let mut args = vec![name];
    if autologin {
        args.push("--autologin-tty1");
    }
    let staged = image.with_file_name(STAGED_KEYS);
    if let Some(keys) = keys {
        fs::write(&staged, keys)
            .with_context(|| format!("failed to write {}", staged.display()))?;
        args.extend(["--ssh-key", STAGED_KEYS]);
    }
    let edited = docker::run(workspace, "usb", &args);
    fs::remove_file(&staged).ok();
    edited
}

/// The OpenSSH public keys in `text`, as `ssh-keygen` writes them to a `.pub` file: one per line,
/// each a key type, the key in base64, and an optional comment. It refuses a private key, whose
/// file sits next to the `.pub` one.
fn public_keys(text: &str) -> Result<String> {
    ensure!(
        !text.contains("PRIVATE KEY"),
        "this is a private key: pass its .pub file"
    );
    let mut keys = String::new();
    for (index, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut fields = line.split_ascii_whitespace();
        let (kind, key) = (fields.next().unwrap_or_default(), fields.next());
        let known = ["ssh-", "ecdsa-sha2-", "sk-ssh-", "sk-ecdsa-sha2-"];
        let base64 = |key: &str| {
            key.bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || b"+/=".contains(&byte))
        };
        ensure!(
            known.iter().any(|prefix| kind.starts_with(prefix)) && key.is_some_and(base64),
            "line {} isn't an OpenSSH public key",
            index + 1
        );
        keys.push_str(line);
        keys.push('\n');
    }
    ensure!(!keys.is_empty(), "there's no public key in it");
    Ok(keys)
}

/// The USB image's hvloader configuration: hv's defaults, and the root disk's kernel, initramfs,
/// and command line. Unlike the one that QEMU scenarios get (`qemu::hv_toml`), it never has a
/// development-only setting: the image boots real hardware.
fn hv_toml(cmdline: &str) -> Result<String> {
    ensure!(
        !cmdline.chars().any(|c| c.is_ascii_control() && c != '\t'),
        "the root's command line has a control character, which hv.toml can't hold"
    );
    let cmdline = cmdline.replace('\\', r"\\").replace('"', r#"\""#);
    Ok(format!(
        r#"# hvloader's configuration on the bare-metal USB image (docs/bare-metal.md). It has no
# development-only settings. To debug a boot, add `log = "debug"` (or "trace") under [hv]. hv's
# serial console is COM1; `serial` picks another port ("com2" to "com4"), or "none".
[hv]
image = '\EFI\hv\hv.elf'

[root]
kernel = '\EFI\hv\vmlinuz'
initrd = '\EFI\hv\initramfs.img'
cmdline = "{cmdline}"
"#
    ))
}

/// Writes a USB image to `path`: the disk image `root`, with the ESP image `esp` in place of the
/// disk's ESP. Every partition keeps its GUID, since the root's command line names its root
/// partition by it and its /etc/fstab the ESP; only their positions change, with the ESP's size.
/// `finish` gets the written image before it goes to `path`, which happens only once it's complete,
/// so that a failed run leaves no image to write to a USB stick.
pub fn write_usb(
    path: &Path,
    esp: &[u8],
    root: &Path,
    finish: impl FnOnce(&Path) -> Result<()>,
) -> Result<()> {
    let mut source =
        File::open(root).with_context(|| format!("failed to open {}", root.display()))?;
    let mut name = path.file_name().unwrap_or_default().to_owned();
    name.push(".part");
    let partial = path.with_file_name(name);
    let mut disk = File::create(&partial)
        .with_context(|| format!("failed to create {}", partial.display()))?;
    let written = usb_disk(&mut disk, esp, &mut source);
    drop(disk);
    if let Err(error) = written.and_then(|()| finish(&partial)) {
        fs::remove_file(&partial).ok();
        let source = root.display();
        return Err(error.context(format!("failed to write {} from {source}", path.display())));
    }
    fs::rename(&partial, path).with_context(|| {
        format!(
            "failed to rename {} to {}",
            partial.display(),
            path.display()
        )
    })
}

/// Writes the USB image of [`write_usb`] to `disk`.
fn usb_disk(
    disk: &mut (impl Write + Seek),
    esp: &[u8],
    root: &mut (impl Read + Seek),
) -> Result<()> {
    let table = gpt::read(root)?;
    let esps = table.partitions.iter().filter(|old| old.kind == gpt::ESP);
    ensure!(esps.count() == 1, "the root disk must have one ESP");
    let esp_size = esp.len() as u64;
    ensure!(
        esp_size.is_multiple_of(gpt::BLOCK),
        "the ESP image's size isn't a multiple of the block size"
    );
    let sizes: Vec<_> = table
        .partitions
        .iter()
        .map(|old| {
            if old.kind == gpt::ESP {
                esp_size
            } else {
                old.size()
            }
        })
        .collect();
    let (extents, blocks) = gpt::layout(&sizes);
    let partitions: Vec<_> = table
        .partitions
        .iter()
        .zip(extents)
        .map(|(old, (first_lba, last_lba))| gpt::Partition {
            first_lba,
            last_lba,
            ..old.clone()
        })
        .collect();
    let (start, end) = gpt::tables(table.disk_guid, &partitions, blocks)?;
    disk.write_all(&start)?;
    for (old, new) in table.partitions.iter().zip(&partitions) {
        disk.seek(SeekFrom::Start(new.offset()))?;
        if old.kind == gpt::ESP {
            disk.write_all(esp)?;
        } else {
            root.seek(SeekFrom::Start(old.offset()))?;
            copy(root, disk, old.size())?;
        }
    }
    disk.seek(SeekFrom::Start(blocks * gpt::BLOCK - end.len() as u64))?;
    disk.write_all(&end)?;
    Ok(())
}

/// Copies `size` bytes from `from` to `to`. It seeks over each MiB of zeros instead of writing it,
/// so a sparse file keeps the hole.
fn copy(from: &mut impl Read, to: &mut (impl Write + Seek), mut size: u64) -> Result<()> {
    const CHUNK: u64 = 1 << 20;
    let mut buffer = vec![0; CHUNK as usize];
    while size > 0 {
        let chunk = &mut buffer[..size.min(CHUNK) as usize];
        from.read_exact(chunk)
            .context("the root disk ends inside a partition")?;
        if chunk.iter().all(|&byte| byte == 0) {
            to.seek(SeekFrom::Current(chunk.len() as i64))?;
        } else {
            to.write_all(chunk)?;
        }
        size -= chunk.len() as u64;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
