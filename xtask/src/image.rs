//! `cargo xtask image usb`: the bare-metal test machine's USB image (docs/PLAN.md sections 4.9 and
//! 9.4; docs/bare-metal.md). It's the root disk that `cargo xtask images` builds with the Image
//! Customizer, with an ESP that boots hv in place of the disk's own, then the Azure Linux child's
//! disk and an empty volume for unattended runs' results.

use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Component, Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use fatfs::{FatType, FormatVolumeOptions};
use sha2::{Digest, Sha256};

use crate::esp::RootBoot;
use crate::workspace::Workspace;
use crate::{build, docker, esp, gpt};

pub mod ladder;

#[derive(clap::Args)]
pub struct Args {
    #[command(subcommand)]
    image: Image,
}

#[derive(clap::Subcommand)]
enum Image {
    /// The USB image, target/images/usb.raw: target/images/root.raw (from `cargo xtask images`)
    /// with an ESP that boots hv, which boots the disk's kernel as its root, then the HVCHILD
    /// partition, which holds target/images/child.raw, and an empty HVRESULTS
    Usb(Usb),
}

/// The largest `HVRESULTS` that an image gets, in GiB.
pub const MAX_RESULTS_GIB: u64 = 64;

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
    /// The size of the HVRESULTS partition, in GiB: the FAT32 volume that keeps unattended runs'
    /// plans and results (docs/bare-metal.md)
    #[arg(long, value_name = "GIB", default_value_t = 4)]
    #[arg(value_parser = clap::value_parser!(u64).range(1..=MAX_RESULTS_GIB))]
    results_gib: u64,
    /// Make the image the unattended ladder's stick, whose default plan is the plan.toml in FILE:
    /// hvloader's [ladder], and a build of hv for each variant that the plan names
    /// (docs/bare-metal.md, "Unattended runs")
    #[arg(long, value_name = "FILE")]
    ladder: Option<PathBuf>,
    /// The ladder's stick updates itself, with updates signed by the key whose OpenSSH ssh-ed25519
    /// public key is in FILE (a .pub file), which goes into the root filesystem. Off by default
    /// (docs/bare-metal.md, "Self-update")
    #[arg(long, value_name = "FILE", requires = "ladder")]
    update_key: Option<PathBuf>,
}

/// The names of the partitions that a USB image adds after the root disk's: the Azure Linux
/// child's disk, and the results volume, whose FAT volume label is its name too.
const CHILD: &str = "HVCHILD";
const RESULTS: &str = "HVRESULTS";

/// The smallest HVRESULTS: the least that a FAT32 volume of 512-byte clusters takes, rounded up.
const MIN_RESULTS: u64 = 64 << 20;

/// What the stick's root command line adds, in its boots with hv and without, so that Linux never
/// brings up the machine's internal disks (docs/bare-metal.md, safety rule 6): the kernel refuses to
/// load client machines' storage drivers as modules (`module_blacklist`), and skips the init calls
/// of those that are built in (`initcall_blacklist`), as kernel-hv's NVMe and legacy IDE drivers
/// are. The stick itself is USB storage, which stays.
pub const STICK_ARGS: &str = "module_blacklist=nvme,ahci,vmd,ata_piix,ata_generic,pata_acpi,\
    mmc_block,ufshcd_pci initcall_blacklist=nvme_init,ahci_pci_driver_init,vmd_drv_init,piix_init,\
    ata_generic_pci_driver_init,pacpi_pci_driver_init,mmc_blk_init,ufshcd_pci_driver_init";

/// What follows the root disk's partitions on a USB image (docs/bare-metal.md).
pub struct Stick<'a> {
    /// The disk image that the HVCHILD partition holds, the Azure Linux child's, which OpenVMM
    /// boots as a child partition's disk. Without one, there's no HVCHILD.
    pub child: Option<&'a Path>,
    /// The size of HVRESULTS, an empty FAT32 volume, in bytes: a multiple of 1 MiB, and at least
    /// 64 MiB.
    pub results: u64,
}

/// The name, in target/images, under which the build container gets `--ssh-key`'s keys.
const STAGED_KEYS: &str = "usb.authorized_keys";

/// The name, in target/images, under which the build container gets `--update-key`'s key.
const STAGED_UPDATE_KEY: &str = "usb.update_key";

pub fn run(workspace: &Workspace, args: &Args) -> Result<()> {
    match &args.image {
        Image::Usb(args) => usb(workspace, args),
    }
}

/// Writes target/images/usb.raw, holding the checkout's lock, so that no `cargo xtask images`
/// rewrites what the image is made from meanwhile, and no other `image usb` shares its files.
fn usb(workspace: &Workspace, args: &Usb) -> Result<()> {
    let _lock = docker::lock(&workspace.root)?;
    let dir = workspace.root.join("target").join("images");
    let [root, child] = ["root.raw", "child.raw"].map(|name| dir.join(name));
    for disk in [&root, &child] {
        ensure!(
            disk.is_file(),
            "{} is missing: cargo xtask images builds it",
            disk.display()
        );
    }
    let update_key = match &args.update_key {
        Some(path) => {
            let text = fs::read_to_string(path)
                .with_context(|| format!("failed to read {}", path.display()))?;
            Some(update_key(&text).with_context(|| format!("{}", path.display()))?)
        }
        None => None,
    };
    let keys = match &args.ssh_key {
        Some(path) => {
            let text = fs::read_to_string(path)
                .with_context(|| format!("failed to read {}", path.display()))?;
            Some(public_keys(&text).with_context(|| format!("{}", path.display()))?)
        }
        None => None,
    };
    let plan = match &args.ladder {
        Some(path) => Some(ladder::Plan::read(workspace, path, args.build.release)?),
        None => None,
    };
    let (boot, minimal) = (dir.join("root-boot"), dir.join("minimal"));
    let files = stick_files(
        workspace,
        &boot,
        &minimal,
        args.build.release,
        plan.as_ref(),
        "",
    )?;
    let path = dir.join("usb.raw");
    let stick = Stick {
        child: Some(child.as_path()),
        results: args.results_gib << 30,
    };
    write_usb(&path, &esp::build(&files)?, &root, &stick, |image| {
        test_lab(workspace, image, args.autologin_tty1, keys.as_deref())?;
        sign_updates(workspace, image, update_key.as_deref())
    })?;
    println!("{}", path.display());
    Ok(())
}

/// The ESP's files of the stick: hvloader, hv, the root's kernel and initramfs from `boot` (as
/// `cargo xtask images` writes them to target/images/root-boot) with the stick's hv.toml, and the
/// minimal child from `minimal`, with `plan`'s files for the ladder's stick. Builds hv and hvloader
/// with the release profile if `release`. The root's command lines end with `extra`, if any, which
/// only a rehearsal gives.
pub fn stick_files(
    workspace: &Workspace,
    boot: &Path,
    minimal: &Path,
    release: bool,
    plan: Option<&ladder::Plan>,
    extra: &str,
) -> Result<Vec<(String, Vec<u8>)>> {
    let boot = RootBoot::read(boot)?;
    let mut cmdline = format!("{} {STICK_ARGS}", boot.cmdline);
    if !extra.is_empty() {
        cmdline = format!("{cmdline} {extra}");
    }
    let toml = match plan {
        Some(plan) => plan.hv_toml(&cmdline)?,
        None => hv_toml(&cmdline)?,
    };
    let built = build::build(workspace, release, &[])?;
    let mut files = esp::hv_files(&built, "hvloader")?;
    // hvloader also gets the path that a firmware boot entry names.
    let loader = files[0].1.clone();
    files.push(("EFI/hv/hvloader.efi".to_owned(), loader));
    files.extend(boot.files(toml));
    files.extend(minimal_files(minimal)?);
    if let Some(plan) = plan {
        files.extend(plan.files(workspace, &cmdline)?);
    }
    Ok(files)
}

/// The minimal child's kernel and initramfs (images/minimal), which `cargo xtask images` builds in
/// `dir`, as ESP files in `\EFI\hv\minimal\`: the root's tests run it as a child partition.
fn minimal_files(dir: &Path) -> Result<Vec<(String, Vec<u8>)>> {
    ["vmlinuz", "initramfs.img"]
        .into_iter()
        .map(|name| {
            let path = dir.join(name);
            let data = fs::read(&path).with_context(|| {
                format!(
                    "failed to read {}: cargo xtask images builds it",
                    path.display()
                )
            })?;
            Ok((format!("EFI/hv/minimal/{name}"), data))
        })
        .collect()
}

/// Applies the test-lab options to the root partition of `image`, which is in target/images:
/// docker/scripts/usb.sh edits it in the build container. The caller holds the checkout's lock.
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
    let edited = docker::run_locked(workspace, "usb", &args);
    fs::remove_file(&staged).ok();
    edited
}

/// Gives the stick at `image` the update key `key`, if there's one: docker/scripts/usb.sh writes it
/// into the root filesystem as `/etc/hv/bm/allowed_signers`. The caller holds the checkout's lock.
fn sign_updates(workspace: &Workspace, image: &Path, key: Option<&str>) -> Result<()> {
    let Some(key) = key else {
        return Ok(());
    };
    let name = image
        .file_name()
        .and_then(|name| name.to_str())
        .context("the image's name isn't UTF-8")?;
    let staged = image.with_file_name(STAGED_UPDATE_KEY);
    fs::write(&staged, key).with_context(|| format!("failed to write {}", staged.display()))?;
    let edited = docker::run_locked(workspace, "usb", &[name, "--update-key", STAGED_UPDATE_KEY]);
    fs::remove_file(&staged).ok();
    edited
}

/// The update key in `text`, a `.pub` file's: one OpenSSH public key, of type ssh-ed25519, as
/// `ssh-keygen -Y verify` takes it.
fn update_key(text: &str) -> Result<String> {
    let keys = public_keys(text)?;
    let mut lines = keys.lines();
    let (Some(key), None) = (lines.next(), lines.next()) else {
        bail!("an update key is one public key");
    };
    ensure!(
        key.split_ascii_whitespace().next() == Some("ssh-ed25519"),
        "an update key is an ssh-ed25519 key"
    );
    Ok(format!("{key}\n"))
}

/// The smallest RSA modulus that sshd takes, in bits (OpenSSH's `RequiredRSASize`).
const RSA_BITS: usize = 1024;

/// Whether `fields`, the SSH strings that follow the type's name in a key's blob, make up a public
/// key of `kind` that the root's sshd takes (RFC 4253, RFC 5656, RFC 8709, and OpenSSH's
/// PROTOCOL.u2f): Ed25519's 32-byte key; RSA's exponent and a modulus of at least [`RSA_BITS`];
/// ECDSA's curve, the one that the type names, and its uncompressed point; and, for security keys,
/// the application too. It checks the structure that ssh-keygen writes, not the keys' mathematics,
/// such as whether an ECDSA point is on its curve: only a crafted key fails that, and sshd then
/// refuses it at login.
fn public_key(kind: &str, fields: &[&[u8]]) -> bool {
    // An uncompressed point on the curve: 0x04, then both coordinates.
    let point = |curve: &[u8], point: &[u8]| {
        let size = match curve {
            b"nistp256" => 32,
            b"nistp384" => 48,
            b"nistp521" => 66,
            _ => return false,
        };
        point.len() == 1 + 2 * size && point[0] == 4
    };
    // A positive mpint (RFC 4251): its bits, without the sign byte and leading zeros.
    let bits = |mpint: &[u8]| {
        let digits = match mpint.iter().position(|&byte| byte != 0) {
            Some(first) => &mpint[first..],
            None => return 0,
        };
        if mpint[0] & 0x80 != 0 {
            return 0;
        }
        digits.len() * 8 - digits[0].leading_zeros() as usize
    };
    match (kind, fields) {
        ("ssh-ed25519", [key]) => key.len() == 32,
        ("sk-ssh-ed25519@openssh.com", [key, application]) => {
            key.len() == 32 && !application.is_empty()
        }
        ("ssh-rsa", [exponent, modulus]) => bits(exponent) > 1 && bits(modulus) >= RSA_BITS,
        ("ecdsa-sha2-nistp256" | "ecdsa-sha2-nistp384" | "ecdsa-sha2-nistp521", [curve, q]) => {
            kind.strip_prefix("ecdsa-sha2-").map(str::as_bytes) == Some(*curve) && point(curve, q)
        }
        ("sk-ecdsa-sha2-nistp256@openssh.com", [curve, q, application]) => {
            *curve == b"nistp256" && point(curve, q) && !application.is_empty()
        }
        _ => false,
    }
}

/// The OpenSSH public keys in `text`, as `ssh-keygen` writes them to a `.pub` file: one per line,
/// each a key type, the key's blob in base64, and an optional comment. Each blob must decode to
/// a key of its type that sshd can use ([`public_key`]). It refuses a private key, whose file sits
/// next to the `.pub` one.
fn public_keys(text: &str) -> Result<String> {
    // A PEM block's header, such as OpenSSH's "-----BEGIN OPENSSH PRIVATE KEY-----".
    let private =
        |line: &str| line.starts_with("-----BEGIN ") && line.ends_with("PRIVATE KEY-----");
    ensure!(
        !text.lines().any(|line| private(line.trim())),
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
        let blob = key.and_then(base64).unwrap_or_default();
        let valid = ssh_strings(&blob).is_some_and(|strings| match strings.split_first() {
            Some((name, fields)) => *name == kind.as_bytes() && public_key(kind, fields),
            None => false,
        });
        ensure!(
            valid,
            "line {} isn't an OpenSSH public key of a type that sshd takes",
            index + 1
        );
        keys.push_str(line);
        keys.push('\n');
    }
    ensure!(!keys.is_empty(), "there's no public key in it");
    Ok(keys)
}

/// The bytes that `text` encodes in base64 with padding, or `None` if it isn't such a text.
fn base64(text: &str) -> Option<Vec<u8>> {
    let text = text.as_bytes();
    if text.is_empty() || !text.len().is_multiple_of(4) {
        return None;
    }
    let mut bytes = Vec::new();
    let (chunks, _) = text.as_chunks::<4>();
    for (index, chunk) in chunks.iter().enumerate() {
        let padding = chunk.iter().rev().take_while(|&&byte| byte == b'=').count();
        if padding > 2 || (padding > 0 && index + 1 != chunks.len()) {
            return None;
        }
        let mut value = 0u32;
        for &byte in &chunk[..4 - padding] {
            let digit = match byte {
                b'A'..=b'Z' => byte - b'A',
                b'a'..=b'z' => byte - b'a' + 26,
                b'0'..=b'9' => byte - b'0' + 52,
                b'+' => 62,
                b'/' => 63,
                _ => return None,
            };
            value = value << 6 | u32::from(digit);
        }
        value <<= 6 * padding;
        bytes.extend_from_slice(&value.to_be_bytes()[1..4 - padding]);
    }
    Some(bytes)
}

/// The SSH strings (RFC 4251: a 32-bit big-endian length, then the bytes) that make up all of
/// `blob`, or `None` if it isn't a sequence of them.
fn ssh_strings(mut blob: &[u8]) -> Option<Vec<&[u8]>> {
    let mut strings = Vec::new();
    while let Some((length, rest)) = blob.split_first_chunk::<4>() {
        let length = usize::try_from(u32::from_be_bytes(*length)).ok()?;
        let string = rest.get(..length)?;
        strings.push(string);
        blob = &rest[length..];
    }
    blob.is_empty().then_some(strings)
}

/// The USB image's hvloader configuration: hv's defaults, and the root disk's kernel, initramfs,
/// and command line. Unlike the one that QEMU scenarios get (`qemu::hv_toml`), it never has a
/// development-only setting: the image boots real hardware.
fn hv_toml(cmdline: &str) -> Result<String> {
    let cmdline = toml_string(cmdline)?;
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

/// `text` as the inside of a TOML basic string, which hvloader's parser reads back.
fn toml_string(text: &str) -> Result<String> {
    ensure!(
        !text.chars().any(|c| c.is_ascii_control() && c != '\t'),
        "the root's command line has a control character, which hv.toml can't hold"
    );
    Ok(text.replace('\\', r"\\").replace('"', r#"\""#))
}

/// Writes a USB image to `path`: the disk image `root`, with the ESP image `esp` in place of the
/// disk's ESP, then `stick`'s partitions. Every partition of the root disk keeps its GUID, since
/// the root's command line names its root partition by it and its /etc/fstab the ESP; only their
/// positions change, with the ESP's size. `finish` gets the written image before it goes to
/// `path`, which happens only once it's complete, so that a failed run leaves no image to write to
/// a USB stick.
pub fn write_usb(
    path: &Path,
    esp: &[u8],
    root: &Path,
    stick: &Stick,
    finish: impl FnOnce(&Path) -> Result<()>,
) -> Result<()> {
    let open = |path: &Path| {
        File::open(path).with_context(|| format!("failed to open {}", path.display()))
    };
    let mut source = open(root)?;
    let mut child = stick.child.map(open).transpose()?;
    let mut name = path.file_name().unwrap_or_default().to_owned();
    name.push(".part");
    let partial = path.with_file_name(name);
    // fatfs reads the volume that it formats.
    let mut disk = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(true)
        .open(&partial)
        .with_context(|| format!("failed to create {}", partial.display()))?;
    let written = usb_disk(&mut disk, esp, &mut source, child.as_mut(), stick.results);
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

/// Writes the USB image of [`write_usb`] to `disk`: `child`'s bytes in HVCHILD, if there's a child,
/// and an HVRESULTS of `results` bytes.
fn usb_disk<C: Read + Seek>(
    disk: &mut (impl Read + Write + Seek),
    esp: &[u8],
    root: &mut (impl Read + Seek),
    mut child: Option<&mut C>,
    results: u64,
) -> Result<()> {
    let table = gpt::read(root)?;
    let esps = table.partitions.iter().filter(|old| old.kind == gpt::ESP);
    ensure!(esps.count() == 1, "the root disk must have one ESP");
    let esp_size = esp.len() as u64;
    ensure!(
        esp_size.is_multiple_of(gpt::BLOCK),
        "the ESP image's size isn't a multiple of the block size"
    );
    ensure!(
        results >= MIN_RESULTS && results.is_multiple_of(1 << 20),
        "{RESULTS} must be a whole number of MiB, and at least {} MiB",
        MIN_RESULTS >> 20
    );
    let child_size = match child.as_mut() {
        Some(child) => {
            let size = child.seek(SeekFrom::End(0))?;
            ensure!(
                size > 0 && size.is_multiple_of(gpt::BLOCK),
                "the child's disk image isn't a whole number of blocks"
            );
            Some(size)
        }
        None => None,
    };
    let mut sizes: Vec<_> = table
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
    sizes.extend(child_size);
    sizes.push(results);
    let (extents, blocks) = gpt::layout(&sizes);
    let mut extents = extents.into_iter();
    let mut partitions: Vec<_> = table
        .partitions
        .iter()
        .zip(&mut extents)
        .map(|(old, (first_lba, last_lba))| gpt::Partition {
            first_lba,
            last_lba,
            ..old.clone()
        })
        .collect();
    let added = child_size.map(|_| (gpt::LINUX_DATA, CHILD));
    for ((kind, name), (first_lba, last_lba)) in added
        .into_iter()
        .chain([(gpt::BASIC_DATA, RESULTS)])
        .zip(extents)
    {
        partitions.push(gpt::Partition {
            kind,
            guid: partition_guid(&table.disk_guid, name),
            first_lba,
            last_lba,
            attributes: 0,
            name: gpt::name(name)?,
        });
    }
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
    let mut added = partitions[table.partitions.len()..].iter();
    if let Some(child) = child {
        let partition = added
            .next()
            .expect("HVCHILD follows the root disk's partitions");
        disk.seek(SeekFrom::Start(partition.offset()))?;
        child.seek(SeekFrom::Start(0))?;
        copy(child, disk, partition.size())?;
    }
    format_results(disk, added.next().expect("HVRESULTS comes last"))?;
    disk.seek(SeekFrom::Start(blocks * gpt::BLOCK - end.len() as u64))?;
    disk.write_all(&end)?;
    Ok(())
}

/// The GUID of the partition that a USB image adds as `name`: a version 8 UUID (RFC 9562) made of
/// SHA-256's digest of the root disk's GUID and `name`. `cargo xtask images` gives each disk a GUID
/// of its own, so every image's partitions have their own GUIDs too, and a rebuild from the same
/// disk makes the same image.
fn partition_guid(disk: &[u8; 16], name: &str) -> [u8; 16] {
    let digest = Sha256::new()
        .chain_update(disk)
        .chain_update(name)
        .finalize();
    let mut guid: [u8; 16] = digest[..16]
        .try_into()
        .expect("SHA-256's digest has 32 bytes");
    // The version is the high nibble of the third field, which GPT stores little-endian, and the
    // variant is the top two bits of the fourth.
    guid[7] = guid[7] & 0x0f | 0x80;
    guid[8] = guid[8] & 0x3f | 0x80;
    guid
}

/// Formats `partition` of `disk` as an empty FAT32 volume labeled HVRESULTS, which hvloader finds
/// by its label, and Windows reads without tools. Its volume ID comes from the partition's GUID, so
/// it differs from the ESP's.
fn format_results(disk: &mut (impl Read + Write + Seek), partition: &gpt::Partition) -> Result<()> {
    let mut label = [b' '; 11];
    label[..RESULTS.len()].copy_from_slice(RESULTS.as_bytes());
    let (id, _) = partition
        .guid
        .split_first_chunk()
        .expect("a GUID has 16 bytes");
    let options = FormatVolumeOptions::new()
        .fat_type(FatType::Fat32)
        .volume_label(label)
        .volume_id(u32::from_le_bytes(*id));
    let volume = Window {
        disk,
        offset: partition.offset(),
        size: partition.size(),
        position: 0,
    };
    fatfs::format_volume(volume, options).with_context(|| format!("failed to format {RESULTS}"))
}

/// Writes a disk to `path` with the ESP image `esp`, then an empty HVRESULTS of the smallest size,
/// as the USB image lays them out, for a scenario that checks hvloader's records without a root
/// disk (tests/scenarios/README.md).
pub fn write_esp_disk(path: &Path, esp: &[u8]) -> Result<()> {
    let disk_guid = partition_guid(&[0; 16], "scenario");
    let (extents, blocks) = gpt::layout(&[esp.len() as u64, MIN_RESULTS]);
    let mut partitions = Vec::new();
    for ((kind, name), (first_lba, last_lba)) in [(gpt::ESP, "ESP"), (gpt::BASIC_DATA, RESULTS)]
        .into_iter()
        .zip(extents)
    {
        partitions.push(gpt::Partition {
            kind,
            guid: partition_guid(&disk_guid, name),
            first_lba,
            last_lba,
            attributes: 0,
            name: gpt::name(name)?,
        });
    }
    let (start, end) = gpt::tables(disk_guid, &partitions, blocks)?;
    let mut disk = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(true)
        .open(path)
        .with_context(|| format!("failed to create {}", path.display()))?;
    disk.write_all(&start)?;
    disk.seek(SeekFrom::Start(partitions[0].offset()))?;
    disk.write_all(esp)?;
    format_results(&mut disk, &partitions[1])?;
    disk.seek(SeekFrom::Start(blocks * gpt::BLOCK - end.len() as u64))?;
    disk.write_all(&end)?;
    Ok(())
}

/// Copies the files in HVRESULTS, the last partition of the disk at `path`, to the directory `to`.
pub fn copy_results(path: &Path, to: &Path) -> Result<()> {
    let mut disk = OpenOptions::new()
        .read(true)
        .write(true)
        .open(path)
        .with_context(|| format!("failed to open {}", path.display()))?;
    let table = gpt::read(&mut disk)?;
    let name = gpt::name(RESULTS)?;
    let partition = (table.partitions.last())
        .filter(|partition| partition.name == name)
        .with_context(|| format!("{} has no {RESULTS} partition last", path.display()))?;
    let volume = Window {
        disk: &mut disk,
        offset: partition.offset(),
        size: partition.size(),
        position: 0,
    };
    // The guest writes HVRESULTS: a cluster chain that loops, which fatfs follows for good, runs
    // out of the reads that a sound volume needs, each of its bytes about once.
    let volume = Bounded {
        volume,
        left: 2 * partition.size(),
    };
    let volume = fatfs::FileSystem::new(volume, fatfs::FsOptions::new())
        .with_context(|| format!("failed to read {RESULTS}"))?;
    copy_dir(&volume.root_dir(), to)
}

/// Copies the files in `dir`, a FAT volume's directory, to `to`, with its subdirectories.
fn copy_dir<T: Read + Write + Seek>(dir: &fatfs::Dir<'_, T>, to: &Path) -> Result<()> {
    fs::create_dir_all(to).with_context(|| format!("failed to create {}", to.display()))?;
    for entry in dir.iter() {
        let entry = entry?;
        let name = entry.file_name();
        if entry.is_dir() && (name == "." || name == "..") {
            continue;
        }
        let path = to.join(plain_name(&name)?);
        if entry.is_dir() {
            copy_dir(&entry.to_dir(), &path)?;
        } else {
            let mut file = File::create(&path)
                .with_context(|| format!("failed to create {}", path.display()))?;
            let copied = io::copy(&mut entry.to_file(), &mut file)
                .with_context(|| format!("failed to write {}", path.display()))?;
            // A cluster chain cut short ends the file early, without an error.
            ensure!(
                copied == entry.len(),
                "{RESULTS} says that {} has {} bytes, but only {copied} of them could be read",
                path.display(),
                entry.len()
            );
        }
    }
    Ok(())
}

/// `name`, a FAT directory entry's long name, if it's a single plain component of a path: the
/// guest writes HVRESULTS, and fatfs reads its names as they are, so one such as `../hv.log`
/// mustn't reach outside the copy.
fn plain_name(name: &str) -> Result<&str> {
    let mut components = Path::new(name).components();
    let plain = matches!(
        (components.next(), components.next()),
        (Some(Component::Normal(part)), None) if part == name
    );
    ensure!(
        plain,
        "{RESULTS} holds an entry named {name:?}, which isn't a plain file name"
    );
    Ok(name)
}

/// The `size` bytes of `disk` from `offset` on, as a stream of their own: a partition, which fatfs
/// formats in place.
struct Window<'a, T> {
    disk: &'a mut T,
    offset: u64,
    size: u64,
    position: u64,
}

impl<T: Seek> Window<'_, T> {
    /// Seeks `disk` to the window's position, and returns how many of the `len` bytes there are
    /// inside the window.
    fn reach(&mut self, len: usize) -> io::Result<usize> {
        self.disk
            .seek(SeekFrom::Start(self.offset + self.position))?;
        let left = self.size.saturating_sub(self.position);
        Ok(left.min(len as u64) as usize)
    }
}

impl<T: Read + Seek> Read for Window<'_, T> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        let len = self.reach(buffer.len())?;
        let read = self.disk.read(&mut buffer[..len])?;
        self.position += read as u64;
        Ok(read)
    }
}

impl<T: Write + Seek> Write for Window<'_, T> {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        let len = self.reach(buffer.len())?;
        let written = self.disk.write(&buffer[..len])?;
        self.position += written as u64;
        Ok(written)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.disk.flush()
    }
}

impl<T> Seek for Window<'_, T> {
    fn seek(&mut self, to: SeekFrom) -> io::Result<u64> {
        let position = match to {
            SeekFrom::Start(position) => Some(position),
            SeekFrom::End(delta) => self.size.checked_add_signed(delta),
            SeekFrom::Current(delta) => self.position.checked_add_signed(delta),
        };
        self.position = position.ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "a seek before the window's start",
            )
        })?;
        Ok(self.position)
    }
}

/// A volume that reads at most `left` more bytes, then fails every read.
struct Bounded<T> {
    volume: T,
    left: u64,
}

impl<T: Read> Read for Bounded<T> {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        if self.left < buffer.len() as u64 {
            return Err(io::Error::other(format!(
                "{RESULTS} reads more than twice its size: one of its cluster chains loops"
            )));
        }
        let read = self.volume.read(buffer)?;
        self.left -= read as u64;
        Ok(read)
    }
}

impl<T: Write> Write for Bounded<T> {
    fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
        self.volume.write(buffer)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.volume.flush()
    }
}

impl<T: Seek> Seek for Bounded<T> {
    fn seek(&mut self, to: SeekFrom) -> io::Result<u64> {
        self.volume.seek(to)
    }
}

/// Copies `size` bytes from `from` to `to`. It seeks over each MiB of zeros instead of writing it,
/// so a sparse file keeps the hole.
fn copy(from: &mut impl Read, to: &mut (impl Write + Seek), mut size: u64) -> Result<()> {
    const CHUNK: u64 = 1 << 20;
    let mut buffer = vec![0; CHUNK as usize];
    while size > 0 {
        let chunk = &mut buffer[..size.min(CHUNK) as usize];
        from.read_exact(chunk)
            .context("the disk image ends inside a partition")?;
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
