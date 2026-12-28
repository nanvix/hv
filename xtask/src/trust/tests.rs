use std::path::{Path, PathBuf};
use std::{env, fs, process};

use super::outside::Module;
use super::scan::{Finding, scan};
use super::{
    UNVERIFIED, dedup_unverified, entries, foundations, module, module_file, reachable_members,
    repeated, sites, walk,
};
use crate::workspace::{Origin, Package};

const TRUSTED: &str = "\
# Trusted base

| Column | Contents |
|---|---|
| Item | What is trusted |
| Location | The file |

### Instruction wrappers

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_intrinsics::msr::rdmsr` | `crates/hv-intrinsics/src/msr.rs` | One instruction | Probes |

### Assembly

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| AP trampoline | `hv/src/trampoline.S` | Real-mode code | QEMU scenarios |

### Without outer pipes, with alignment and an escaped pipe

Item | Location | Why it's trusted | How it's validated
:---|---|---|---:
`hv_console::serial::write` | `crates/hv-console/src/serial.rs` | Port I/O \\| polling | Scenarios
";

#[test]
fn entries_come_from_tables_with_item_and_location_columns() {
    let entry = |item: &str, location: &str| (item.to_owned(), location.to_owned());
    assert_eq!(
        entries(TRUSTED),
        [
            entry(
                "hv_intrinsics::msr::rdmsr",
                "crates/hv-intrinsics/src/msr.rs"
            ),
            entry("AP trampoline", "hv/src/trampoline.S"),
            entry(
                "hv_console::serial::write",
                "crates/hv-console/src/serial.rs"
            ),
        ]
    );
}

#[test]
fn code_blocks_and_html_comments_list_nothing() {
    let markdown = r#"
```markdown
| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `example::item` | `example.rs` | An example | None |
```

<!--
| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `retired::item` | `retired.rs` | Commented out | None |
-->

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `live::item` | `live.rs` | Listed <!-- for now --> | Tests |
<!-- | `hidden::item` | `hidden.rs` | Hidden | None | -->
| `after::item` | `after.rs` | Not in a table: the comment ended it | None |
"#;
    let entry = |item: &str, location: &str| (item.to_owned(), location.to_owned());
    assert_eq!(entries(markdown), [entry("live::item", "live.rs")]);
}

#[test]
fn sites_come_from_tables_with_names_and_location_columns() {
    let markdown = "\
| Location | Names | Why it may use them |
|---|---|---|
| `crates/hv-vmx/src/run.rs` | `vmlaunch`, `vmwrite` | The checked path |

| Location | Instructions | Why it may use them |
|---|---|---|
| `crates/hv-intrinsics/src/hardware.rs` | `wrmsr`, `cr3` | The model's wrappers |

| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_intrinsics::vmx::vmwrite` | `crates/hv-intrinsics/src/vmx.rs` | One instruction | Review |
";
    let pair = |first: &str, second: &str| (first.to_owned(), second.to_owned());
    assert_eq!(
        sites(markdown, "names"),
        [
            pair("vmlaunch", "crates/hv-vmx/src/run.rs"),
            pair("vmwrite", "crates/hv-vmx/src/run.rs"),
        ]
    );
    assert_eq!(
        sites(markdown, "instructions"),
        [
            pair("wrmsr", "crates/hv-intrinsics/src/hardware.rs"),
            pair("cr3", "crates/hv-intrinsics/src/hardware.rs"),
        ]
    );
    assert_eq!(
        entries(markdown),
        [pair(
            "hv_intrinsics::vmx::vmwrite",
            "crates/hv-intrinsics/src/vmx.rs"
        )]
    );
}

#[test]
fn files_map_to_their_module_paths() {
    let path = |file: &str| module("hv-hwspec", Path::new(file)).join("::");
    assert_eq!(path("lib.rs"), "hv_hwspec");
    assert_eq!(path("main.rs"), "hv_hwspec");
    assert_eq!(path("paging.rs"), "hv_hwspec::paging");
    assert_eq!(path("paging/mod.rs"), "hv_hwspec::paging");
    assert_eq!(path("paging/spec.rs"), "hv_hwspec::paging::spec");
}

#[test]
fn module_declarations_lead_to_their_files() {
    // xtask's own sources: main.rs declares `mod trust;`, and trust.rs `mod outside;`.
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let declaration = |inline: &[&str], name: &str, path: Option<&str>| Module {
        inline: inline.iter().map(|&name| name.to_owned()).collect(),
        dirs: inline.iter().map(|&name| name.to_owned()).collect(),
        name: name.to_owned(),
        path: path.map(str::to_owned),
        conditional: false,
        stem: true,
        marked: false,
    };
    let main = src.join("main.rs");
    let trust = module_file(&main, true, &declaration(&[], "trust", None)).unwrap();
    assert_eq!(trust, (src.join("trust.rs"), false));
    let outside = module_file(&trust.0, false, &declaration(&[], "outside", None)).unwrap();
    assert_eq!(outside, (src.join("trust").join("outside.rs"), false));
    // Inside an inline module `trust` in main.rs, the same file.
    let inline = module_file(&main, true, &declaration(&["trust"], "outside", None)).unwrap();
    assert_eq!(inline, (src.join("trust").join("outside.rs"), false));
    // `#[path]`, from the file's directory; a file that it names is a mod-rs file.
    let path = declaration(&[], "renamed", Some("trust/scan.rs"));
    assert_eq!(
        module_file(&main, true, &path).unwrap(),
        (src.join("trust").join("scan.rs"), true)
    );
    // A module whose file doesn't exist stops the report, and so does a conditional `#[path]`.
    assert!(module_file(&main, true, &declaration(&[], "missing", None)).is_err());
    assert!(
        module_file(
            &main,
            true,
            &declaration(&[], "renamed", Some("missing.rs"))
        )
        .is_err()
    );
    let conditional = Module {
        conditional: true,
        ..declaration(&[], "trust", None)
    };
    assert!(module_file(&main, true, &conditional).is_err());
    // In trust.rs, which isn't a mod-rs file, `#[path = "trust"] mod facade { mod outside; }`
    // starts from trust.rs's own directory, src, as rustc reads it.
    let facade = Module {
        dirs: vec!["trust".to_owned()],
        stem: false,
        ..declaration(&["facade"], "outside", None)
    };
    assert_eq!(
        module_file(&trust.0, false, &facade).unwrap(),
        (src.join("trust").join("outside.rs"), false)
    );
}

#[test]
fn verus_marks_the_files_of_the_modules_that_it_declares() {
    // lib.rs declares `inner` inside `verus!`, which marks it, and `plain` outside it. Each file
    // invokes a macro among a `verus!`'s items, whose items Verus checks only in the marked one.
    // shared.rs is both a marked module's file and an unmarked one's, so it's scanned as each.
    let dir = env::temp_dir().join(format!("hv-xtask-marked-{}", process::id()));
    let src = dir.join("src");
    fs::create_dir_all(&src).unwrap();
    let root = "#[path = \"shared.rs\"] mod shared_plain;\n\
                verus! { mod inner; #[path = \"shared.rs\"] mod shared_checked; }\n\
                mod plain;\n";
    fs::write(src.join("lib.rs"), root).unwrap();
    for file in ["inner.rs", "plain.rs", "shared.rs"] {
        fs::write(src.join(file), "verus! { emit!(); }\n").unwrap();
    }
    let package = Package {
        name: "hv-x".to_owned(),
        dir: dir.clone(),
        target: None,
        os: None,
        verified: true,
        rlimit: None,
        above_margin: Default::default(),
        lint_features: Vec::new(),
        verus_sync: false,
        dependencies: Vec::new(),
        builds_on: Vec::new(),
        proc_macro: false,
        roots: vec![src.join("lib.rs")],
    };
    let walked = walk(&dir, &package);
    fs::remove_dir_all(&dir).unwrap();
    let mut unverified: Vec<_> = (walked.unwrap().into_iter())
        .flat_map(|(_, outside)| outside.unverified)
        .map(|(item, _)| item)
        .collect();
    unverified.sort();
    assert_eq!(
        unverified,
        ["hv_x::plain::emit!", "hv_x::shared_plain::emit!"]
    );
}

#[test]
fn verified_crates_build_only_on_the_workspace_and_verus() {
    use crate::workspace::Origin::{CratesIo, Member, Other};
    let package =
        |name: &str, verified: bool, proc_macro: bool, builds_on: &[(&str, Origin)]| Package {
            name: name.to_owned(),
            dir: PathBuf::new(),
            target: None,
            os: None,
            verified,
            rlimit: None,
            above_margin: Default::default(),
            lint_features: Vec::new(),
            verus_sync: false,
            dependencies: Vec::new(),
            builds_on: (builds_on.iter())
                .map(|&(name, origin)| (name.to_owned(), origin))
                .collect(),
            proc_macro,
            roots: Vec::new(),
        };
    let packages = [
        package(
            "hv-spec",
            true,
            false,
            &[("vstd", CratesIo), ("hv-abi", Member)],
        ),
        package("hv-abi", false, false, &[("bitflags", CratesIo)]),
        package(
            "hv-boot",
            true,
            false,
            &[
                ("hv-spec", Member),
                ("derive", Member),
                ("verus_builtin", CratesIo),
            ],
        ),
        package("derive", false, true, &[("syn", CratesIo)]),
        // A crate that takes Verus's name, but not from crates.io, isn't Verus's.
        package("hv-acpi", true, false, &[("vstd", Other)]),
        // No verified crate builds on hv.
        package("hv", false, false, &[("uefi", CratesIo)]),
    ];
    let foundations = foundations(&packages);
    let members: Vec<_> = (foundations.members.iter())
        .map(|package| package.name.as_str())
        .collect();
    assert_eq!(members, ["hv-abi"]);
    let foreign: Vec<_> = (foundations.foreign.iter())
        .map(|chain| chain.join(" -> "))
        .collect();
    let expected = [
        "hv-spec -> hv-abi -> bitflags",
        "hv-boot -> derive",
        "hv-boot -> hv-spec -> hv-abi -> bitflags",
        "hv-acpi -> vstd",
    ];
    assert_eq!(foreign, expected);
}

#[test]
fn a_crate_reaches_the_workspace_packages_that_it_builds_on() {
    use crate::workspace::Origin::{CratesIo, Member};
    let package = |name: &str, verified: bool, builds_on: &[(&str, Origin)]| Package {
        name: name.to_owned(),
        dir: PathBuf::new(),
        target: None,
        os: None,
        verified,
        rlimit: None,
        above_margin: Default::default(),
        lint_features: Vec::new(),
        verus_sync: false,
        dependencies: Vec::new(),
        builds_on: (builds_on.iter())
            .map(|&(name, origin)| (name.to_owned(), origin))
            .collect(),
        proc_macro: false,
        roots: Vec::new(),
    };
    let packages = [
        package("hv-boot", true, &[("hv-spec", Member), ("vstd", CratesIo)]),
        package("hv-spec", true, &[("hv-abi", Member)]),
        package("hv-abi", false, &[("hv-spec", Member)]),
        package("hv", false, &[("hv-boot", Member)]),
    ];
    // Verified packages too, whose macros expand in it as well, and each once.
    let reached: Vec<_> = (reachable_members(&packages, &packages[0]).into_iter())
        .map(|package| package.name.as_str())
        .collect();
    assert_eq!(reached, ["hv-spec", "hv-abi"]);
}

#[test]
fn finds_rows_listed_twice_and_items_that_share_a_path() {
    let (item, location) = (
        "hv_x::reset".to_owned(),
        "crates/hv-x/src/lib.rs".to_owned(),
    );
    let markdown = "\
| Item | Location | Why it's trusted | How it's validated |
|---|---|---|---|
| `hv_x::reset` | `crates/hv-x/src/lib.rs` | Port I/O | Tests |
| `hv_x::read` | `crates/hv-x/src/lib.rs` | Port I/O | Tests |
| `hv_x::reset` | `crates/hv-x/src/lib.rs` | Port I/O, again | Tests |
";
    let rows = entries(markdown);
    let duplicates = repeated(rows.iter().map(|(item, location)| (item, location)));
    assert_eq!(duplicates, [((&item, &location), 2)]);

    // Alternatives under cfg are two trusted items with one path, so one row would cover both.
    let source = r#"
#[cfg(feature = "fast")]
#[verifier::external_body]
fn reset() {}

#[cfg(not(feature = "fast"))]
#[verifier::external_body]
fn reset() {}
"#;
    let findings = scan(source, &["hv_x".to_owned()]).unwrap();
    let shared = repeated(findings.iter().map(|finding| (&finding.item, &location)));
    assert_eq!(shared, [((&item, &location), 2)]);
}

#[test]
fn only_unverified_findings_merge() {
    // `#[cfg]` alternatives on one line are two trusted items still, which the SHARED check counts.
    let source = "#[cfg(a)] #[verifier::external_body] fn reset() {} \
                  #[cfg(not(a))] #[verifier::external_body] fn reset() {}";
    let location = "crates/hv-x/src/lib.rs".to_owned();
    let mut inventory: Vec<_> = (scan(source, &["hv_x".to_owned()]).unwrap().into_iter())
        .map(|finding| (location.clone(), finding))
        .collect();
    // A macro named `verus` outside `verus!` is both code outside it and a blind spot.
    let verus = || Finding {
        kind: UNVERIFIED,
        item: "hv_x::verus!".to_owned(),
        line: 1,
    };
    inventory.extend([(location.clone(), verus()), (location.clone(), verus())]);
    dedup_unverified(&mut inventory);
    let kinds: Vec<_> = inventory.iter().map(|(_, finding)| finding.kind).collect();
    assert_eq!(kinds, ["external_body", "external_body", UNVERIFIED]);
}
