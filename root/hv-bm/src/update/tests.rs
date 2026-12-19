// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Manifest, Target, check_hv_toml, looks};
use crate::plan::Plan;
use crate::state::{End, State};

const SHA: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

/// The variant `release`'s three files.
const RELEASE: [&str; 3] = [
    "EFI/hv/v/release/hv.elf",
    "EFI/hv/v/release/hv.toml",
    "EFI/hv/v/release/build.json",
];

/// A plan of the run lab-a-002, with one step of hv's variant `release`.
const PLAN: &str = r#"format = 1
run = "lab-a-002"
budget_minutes = 60
max_boots = 8

[[step]]
name = "hv-release"
stage = "hv"
variant = "release"
timeout_minutes = 10
"#;

/// A manifest of the run lab-a-002 that lists `paths`.
fn manifest(paths: &[&str]) -> String {
    let mut text = "format = 1\nrun = \"lab-a-002\"\n".to_owned();
    for path in paths {
        text += &format!("\n[[file]]\npath = \"{path}\"\nsha256 = \"{SHA}\"\nsize = 1\n");
    }
    text
}

#[test]
fn a_manifest_lists_the_plan_and_variants_files_only() {
    let good = manifest(&["plan.toml", RELEASE[0], RELEASE[1], RELEASE[2]]);
    let parsed = Manifest::parse(&good).unwrap();
    assert_eq!(parsed.files[0].target(), Some(Target::Plan));
    assert_eq!(
        parsed.files[1].target(),
        Some(Target::Variant("release", "hv.elf"))
    );
    for path in [
        "EFI/hv/hv.toml",
        "EFI/hv/v/Release/hv.elf",
        "efi/hv/v/release/hv.elf",
        "EFI/hv/v/release/notes.txt",
        "EFI/hv/v/release/sub/hv.elf",
        "EFI/hv/v/com1/hv.elf",
        "EFI/hv/v/../hv.elf",
        "plan.toml.tmp",
    ] {
        assert!(
            Manifest::parse(&manifest(&["plan.toml", path])).is_err(),
            "{path}"
        );
    }
    let twice = manifest(&["plan.toml", RELEASE[0], RELEASE[0]]);
    assert!(Manifest::parse(&twice).is_err());
    assert!(Manifest::parse(&manifest(&[RELEASE[0]])).is_err());
    for (from, to) in [
        (SHA, &SHA[1..]),
        (SHA, &SHA.replace('a', "g")),
        ("format = 1", "format = 2"),
        ("lab-a-002", "Lab-A"),
        ("size = 1", "size = 1\nmode = 7"),
    ] {
        let bad = good.replace(from, to);
        assert!(Manifest::parse(&bad).is_err(), "{bad}");
    }
}

#[test]
fn the_manifest_names_every_file_that_its_plan_boots() {
    let plan = Plan::parse(PLAN).unwrap();
    let full = manifest(&["plan.toml", RELEASE[0], RELEASE[1], RELEASE[2]]);
    Manifest::parse(&full).unwrap().check_plan(&plan).unwrap();
    let partial = Manifest::parse(&manifest(&["plan.toml", RELEASE[0], RELEASE[1]])).unwrap();
    let error = partial.check_plan(&plan).unwrap_err().to_string();
    assert!(error.contains("build.json"), "{error}");
    let other = Plan::parse(&PLAN.replace("lab-a-002", "lab-a-003")).unwrap();
    assert!(Manifest::parse(&full).unwrap().check_plan(&other).is_err());
}

#[test]
fn a_variants_hv_toml_boots_only_its_own_build_and_the_sticks_root() {
    let good = r#"[hv]
image = '\EFI\hv\v\release\hv.elf'
log = "debug"

[root]
kernel = '\EFI\hv\vmlinuz'
initrd = '\EFI\hv\initramfs.img'
cmdline = "ro hv.bm.stage=hv hv.bm.variant=release"
"#;
    check_hv_toml("release", good).unwrap();
    for (from, to) in [
        (r"\v\release\hv.elf", r"\v\debug\hv.elf"),
        (r"\EFI\hv\vmlinuz", r"\EFI\hv\other"),
        ("initrd = '\\EFI\\hv\\initramfs.img'\n", ""),
        // Set at all, even off.
        ("log = \"debug\"", "unsafe_unlocked_platform = false"),
        ("[root]", "[roots]"),
        // The runner's parameters: missing, of another variant, or of a native boot.
        (" hv.bm.stage=hv hv.bm.variant=release", ""),
        ("hv.bm.variant=release", "hv.bm.variant=debug"),
        ("hv.bm.stage=hv hv.bm.variant=release", "hv.bm.stage=native"),
        (
            "cmdline = \"ro hv.bm.stage=hv hv.bm.variant=release\"\n",
            "",
        ),
        // What hv refuses, and quotes, which the runner's parser doesn't read as Linux does.
        ("\"ro ", "\"ro -- "),
        (
            "cmdline = \"ro hv.bm.stage=hv hv.bm.variant=release\"",
            "cmdline = 'ro x=\"a hv.bm.stage=hv hv.bm.variant=release b\"'",
        ),
    ] {
        let bad = good.replace(from, to);
        assert!(check_hv_toml("release", &bad).is_err(), "{bad}");
    }
    // hv's own parameters must fit after the command line, in x86 Linux's 2047 bytes.
    let padded = |count| good.replace("\"ro ", &format!("\"ro {} ", "a".repeat(count)));
    check_hv_toml("release", &padded(1900)).unwrap();
    assert!(check_hv_toml("release", &padded(2000)).is_err());
}

#[test]
fn the_stick_looks_for_an_update_once_its_run_has_ended() {
    let plan = Plan::parse(PLAN).unwrap();
    let mut state = State::new("lab-a-002", 0);
    assert!(!looks(&plan, None));
    assert!(!looks(&plan, Some(&state)));
    state.end = Some(End::PlanDone);
    assert!(looks(&plan, Some(&state)));
    state.run = "lab-a-001".to_owned();
    assert!(!looks(&plan, Some(&state)));
}
