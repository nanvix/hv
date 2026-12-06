// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::{env, fs, process};

use flate2::Compression;
use flate2::write::GzEncoder;
use sha2::{Digest, Sha256};
use tar::{Builder, EntryType, Header};

use super::{MAX_BYTES, MAX_MEMBERS, MAX_PATH, Spellings, unpack};

/// A scratch directory of the test's own.
fn scratch(test: &str) -> PathBuf {
    let name = format!("hv-xtask-bare-metal-unpack-{test}-{}", process::id());
    let dir = env::temp_dir().join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// `<run>.tar.gz` in `dir`, of `entries`: each a path, written into the header as it is, an entry
/// type, and contents.
fn bundle(dir: &Path, run: &str, entries: &[(&str, EntryType, &str)]) -> PathBuf {
    let mut builder = Builder::new(GzEncoder::new(Vec::new(), Compression::default()));
    for &(path, kind, text) in entries {
        let mut header = Header::new_gnu();
        header.as_gnu_mut().unwrap().name[..path.len()].copy_from_slice(path.as_bytes());
        header.set_size(u64::try_from(text.len()).unwrap());
        header.set_mode(0o644);
        header.set_entry_type(kind);
        header.set_cksum();
        builder.append(&header, text.as_bytes()).unwrap();
    }
    let packed = dir.join(format!("{run}.tar.gz"));
    fs::write(&packed, builder.into_inner().unwrap().finish().unwrap()).unwrap();
    packed
}

/// Writes `<run>.sha256` beside `packed`, with `packed`'s digest as `sha256sum` writes it.
fn sum(packed: &Path, run: &str) {
    let digest: String = (Sha256::digest(fs::read(packed).unwrap()).iter())
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let text = format!("{digest}  {run}.tar.gz\n");
    fs::write(packed.with_file_name(format!("{run}.sha256")), text).unwrap();
}

/// `lab-a-001.tar.gz` in `dir`, of `members` that no `Builder` would write: each an entry type,
/// the size that its header says, and the data after it, all at `lab-a-001/plan.toml`.
fn forged(dir: &Path, members: &[(EntryType, u64, &[u8])]) -> PathBuf {
    let mut builder = Builder::new(GzEncoder::new(Vec::new(), Compression::default()));
    for &(kind, size, data) in members {
        let mut header = Header::new_ustar();
        header.set_path("lab-a-001/plan.toml").unwrap();
        header.set_size(size);
        header.set_entry_type(kind);
        header.set_cksum();
        builder.append(&header, data).unwrap();
    }
    let packed = dir.join("lab-a-001.tar.gz");
    fs::write(&packed, builder.into_inner().unwrap().finish().unwrap()).unwrap();
    packed
}

#[test]
fn unpacks_a_bundle_that_checks_out() {
    let dir = scratch("good");
    // The run's directory's mode, 0o644 as `bundle` writes it, lets no one into it on Unix: the
    // unpacker leaves modes to the host.
    let entries = [
        ("lab-a-001/", EntryType::Directory, ""),
        ("lab-a-001/plan.toml", EntryType::Regular, "format = 1\n"),
        ("lab-a-001/boot/0000/boot.json", EntryType::Regular, "{}"),
    ];
    let packed = bundle(&dir, "lab-a-001", &entries);
    sum(&packed, "lab-a-001");
    let into = dir.join("unpacked");
    fs::create_dir_all(into.join("stale")).unwrap();
    let run = unpack(&packed, &into, MAX_BYTES).unwrap();
    assert_eq!(run, into.join("lab-a-001"));
    assert_eq!(
        fs::read_to_string(run.join("plan.toml")).unwrap(),
        "format = 1\n"
    );
    assert!(run.join("boot/0000/boot.json").is_file() && !into.join("stale").exists());

    // A bundle within what unpacking empties stays as it is.
    let within = into.join("lab-a-001.tar.gz");
    fs::copy(&packed, &within).unwrap();
    let error = unpack(&within, &into, MAX_BYTES).unwrap_err();
    assert!(
        format!("{error:#}").contains("which unpacking empties"),
        "{error:#}"
    );
    assert!(within.is_file() && run.join("plan.toml").is_file());

    // A bundle that changed after its checksum was written doesn't unpack.
    let other = [("lab-a-001/plan.toml", EntryType::Regular, "format = 2\n")];
    bundle(&dir, "lab-a-001", &other);
    let error = unpack(&packed, &into, MAX_BYTES).unwrap_err();
    assert!(format!("{error:#}").contains("SHA-256"), "{error:#}");
    // Nor does one beside a checksum file too large to be one.
    fs::write(dir.join("lab-a-001.sha256"), "0".repeat(2048)).unwrap();
    let error = unpack(&packed, &into, MAX_BYTES).unwrap_err();
    assert!(format!("{error:#}").contains("not one line"), "{error:#}");
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn keeps_to_its_limits() {
    let dir = scratch("limits");
    let plan = ("lab-a-001/plan.toml", EntryType::Regular, "format = 1\n");
    let packed = bundle(&dir, "lab-a-001", &[plan]);
    let error = unpack(&packed, &dir.join("unpacked"), 10).unwrap_err();
    assert!(
        format!("{error:#}").contains("more than 10 bytes"),
        "{error:#}"
    );
    let top = ("lab-a-001/", EntryType::Directory, "");
    let packed = bundle(&dir, "lab-a-001", &vec![top; MAX_MEMBERS + 1]);
    let error = unpack(&packed, &dir.join("unpacked"), MAX_BYTES).unwrap_err();
    let why = format!("more than {MAX_MEMBERS} members");
    assert!(format!("{error:#}").contains(&why), "{error:#}");
    // A pax header, which tar would apply to what follows and read into memory whole, doesn't
    // unpack: this one's `size=0` would have hidden a header in the file's data from a raw read.
    let mut hidden = Header::new_ustar();
    hidden.set_path("lab-a-001/plan.toml").unwrap();
    hidden.set_size(1 << 30);
    hidden.set_entry_type(EntryType::XHeader);
    hidden.set_cksum();
    let file = [&hidden.as_bytes()[..], &[0; 512]].concat();
    let pax: &[u8] = b"10 size=0\n";
    let packed = forged(
        &dir,
        &[
            (EntryType::XHeader, 10, pax),
            (EntryType::Regular, 1024, &file),
        ],
    );
    let error = unpack(&packed, &dir.join("unpacked"), MAX_BYTES).unwrap_err();
    assert!(
        format!("{error:#}").contains("only files and directories"),
        "{error:#}"
    );
    assert!(!dir.join("unpacked").exists());
    // A GNU long name, which the unpacker reads itself, has a bound: a path's, with a NUL.
    let long = vec![b'a'; MAX_PATH + 2];
    let packed = forged(
        &dir,
        &[
            (
                EntryType::GNULongName,
                u64::try_from(long.len()).unwrap(),
                &long,
            ),
            (EntryType::Regular, 1, b"x"),
        ],
    );
    let error = unpack(&packed, &dir.join("unpacked"), MAX_BYTES).unwrap_err();
    let why = format!("a long name of more than {MAX_PATH} bytes");
    assert!(format!("{error:#}").contains(&why), "{error:#}");
    // Nor can long names repeat, empty ones included, for none would count as a member.
    let long_names = [(EntryType::GNULongName, 0, &b""[..]); 3];
    let packed = forged(
        &dir,
        &[&long_names[..], &[(EntryType::Regular, 1, b"x")]].concat(),
    );
    let error = unpack(&packed, &dir.join("unpacked"), MAX_BYTES).unwrap_err();
    assert!(
        format!("{error:#}").contains("a long name of no member"),
        "{error:#}"
    );
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn unpacks_a_long_name() {
    let dir = scratch("long");
    let name = format!("{}/boot.json", "d".repeat(120));
    let mut builder = Builder::new(GzEncoder::new(Vec::new(), Compression::default()));
    let mut header = Header::new_gnu();
    header.set_size(2);
    header.set_mode(0o644);
    header.set_entry_type(EntryType::Regular);
    let path = format!("lab-a-001/{name}");
    builder.append_data(&mut header, &path, &b"{}"[..]).unwrap();
    let packed = dir.join("lab-a-001.tar.gz");
    fs::write(&packed, builder.into_inner().unwrap().finish().unwrap()).unwrap();
    let run = unpack(&packed, &dir.join("unpacked"), MAX_BYTES).unwrap();
    assert_eq!(fs::read_to_string(run.join(name)).unwrap(), "{}");
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn reads_every_gzip_member() {
    let dir = scratch("members");
    let mut builder = Builder::new(Vec::new());
    let files = [
        ("lab-a-001/plan.toml", "format = 1\n"),
        ("lab-a-001/boot/0000/boot.json", "{}"),
    ];
    for (path, text) in files {
        let mut header = Header::new_ustar();
        header.set_path(path).unwrap();
        header.set_size(u64::try_from(text.len()).unwrap());
        header.set_entry_type(EntryType::Regular);
        header.set_cksum();
        builder.append(&header, text.as_bytes()).unwrap();
    }
    let tar = builder.into_inner().unwrap();
    let gzip = |bytes: &[u8]| {
        let mut encoder = GzEncoder::new(Vec::new(), Compression::default());
        encoder.write_all(bytes).unwrap();
        encoder.finish().unwrap()
    };
    // Two gzip members, as concatenating two gzip files makes: the first ends after the plan.
    let whole = [gzip(&tar[..1024]), gzip(&tar[1024..])].concat();
    let packed = dir.join("lab-a-001.tar.gz");
    fs::write(&packed, &whole).unwrap();
    let run = unpack(&packed, &dir.join("unpacked"), MAX_BYTES).unwrap();
    assert!(run.join("boot/0000/boot.json").is_file());
    // The second member cut short in its footer, with no checksum beside it.
    fs::write(&packed, &whole[..whole.len() - 4]).unwrap();
    let error = unpack(&packed, &dir.join("unpacked"), MAX_BYTES).unwrap_err();
    assert!(
        format!("{error:#}").contains("the bundle's end"),
        "{error:#}"
    );
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn needs_a_whole_gzip_stream() {
    let dir = scratch("gzip");
    let plan = ("lab-a-001/plan.toml", EntryType::Regular, "format = 1\n");
    let packed = bundle(&dir, "lab-a-001", &[plan]);
    let whole = fs::read(&packed).unwrap();
    // Cut short in its footer, or with its CRC changed, with no checksum beside it: either way,
    // tar reads every member before gzip reads its footer.
    let mut changed = whole.clone();
    changed[whole.len() - 8] ^= 0xff;
    for broken in [&whole[..whole.len() - 4], &changed[..]] {
        fs::write(&packed, broken).unwrap();
        let error = unpack(&packed, &dir.join("unpacked"), MAX_BYTES).unwrap_err();
        assert!(
            format!("{error:#}").contains("the bundle's end"),
            "{error:#}"
        );
    }
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn unpacks_only_the_runs_own_files() {
    let dir = scratch("bad");
    let plan = ("lab-a-001/plan.toml", EntryType::Regular, "format = 1\n");
    for (entry, why) in [
        (
            ("lab-a-001/../evil", EntryType::Regular, "x"),
            "not a path within the bundle",
        ),
        (
            ("/evil", EntryType::Regular, "x"),
            "not a path within the bundle",
        ),
        (
            ("other/evil", EntryType::Regular, "x"),
            "outside the run's directory",
        ),
        (
            ("lab-a-001/link", EntryType::Symlink, ""),
            "only files and directories",
        ),
        (
            ("lab-a-001/plan.toml:hidden", EntryType::Regular, "x"),
            "of portable names",
        ),
        (
            ("lab-a-001/NUL.txt", EntryType::Regular, "x"),
            "of portable names",
        ),
        (
            ("lab-a-001/plan.", EntryType::Regular, "x"),
            "of portable names",
        ),
        (
            ("lab-a-001/PLAN.TOML", EntryType::Regular, "x"),
            "only in case",
        ),
        (
            ("lab-a-001\\plan.toml", EntryType::Regular, "x"),
            "of portable names",
        ),
        (
            ("lab-a-001/Plan.toml/x", EntryType::Regular, "x"),
            "only in case",
        ),
    ] {
        let packed = bundle(&dir, "lab-a-001", &[plan, entry]);
        let error = unpack(&packed, &dir.join("unpacked"), MAX_BYTES).unwrap_err();
        assert!(format!("{error:#}").contains(why), "{}: {error:#}", entry.0);
        assert!(!dir.join("evil").exists());
    }
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn counts_each_directory_that_unpacking_makes() {
    // Implicit directories count, as each is one more on the host's filesystem.
    let mut spellings = Spellings::new(3);
    spellings.add(&["lab-a-001", "boot", "0000"]).unwrap();
    spellings.add(&["lab-a-001", "boot"]).unwrap();
    let error = spellings.add(&["lab-a-001", "boot", "0001"]).unwrap_err();
    let why = "more than 3 files and directories";
    assert!(format!("{error:#}").contains(why), "{error:#}");
}
