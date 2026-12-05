// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::path::{Path, PathBuf};
use std::{env, fs, process};

use flate2::Compression;
use flate2::write::GzEncoder;
use sha2::{Digest, Sha256};
use tar::{Builder, EntryType, Header};

use super::{MAX_BYTES, MAX_MEMBERS, unpack};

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

    // A bundle that changed after its checksum was written doesn't unpack.
    let other = [("lab-a-001/plan.toml", EntryType::Regular, "format = 2\n")];
    bundle(&dir, "lab-a-001", &other);
    let error = unpack(&packed, &into, MAX_BYTES).unwrap_err();
    assert!(format!("{error:#}").contains("SHA-256"), "{error:#}");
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
    // A pax header's size overrides the one that the entry's own header gives.
    let mut builder = Builder::new(GzEncoder::new(Vec::new(), Compression::default()));
    let record = b"12 size=100\n";
    let mut pax = Header::new_ustar();
    pax.set_path("lab-a-001/plan.toml").unwrap();
    pax.set_size(u64::try_from(record.len()).unwrap());
    pax.set_entry_type(EntryType::XHeader);
    pax.set_cksum();
    builder.append(&pax, &record[..]).unwrap();
    let mut header = Header::new_ustar();
    header.set_path("lab-a-001/plan.toml").unwrap();
    header.set_size(10);
    header.set_entry_type(EntryType::Regular);
    header.set_cksum();
    builder.append(&header, &[b'x'; 100][..]).unwrap();
    let packed = dir.join("lab-a-001.tar.gz");
    fs::write(&packed, builder.into_inner().unwrap().finish().unwrap()).unwrap();
    let error = unpack(&packed, &dir.join("unpacked"), 50).unwrap_err();
    assert!(
        format!("{error:#}").contains("more than 50 bytes"),
        "{error:#}"
    );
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
    ] {
        let packed = bundle(&dir, "lab-a-001", &[plan, entry]);
        let error = unpack(&packed, &dir.join("unpacked"), MAX_BYTES).unwrap_err();
        assert!(format!("{error:#}").contains(why), "{}: {error:#}", entry.0);
        assert!(!dir.join("evil").exists());
    }
    fs::remove_dir_all(&dir).unwrap();
}
