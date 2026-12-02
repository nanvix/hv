use std::path::Path;

use super::scan::scan;
use super::{entries, module, repeated};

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
fn files_map_to_their_module_paths() {
    let path = |file: &str| module("hv-hwspec", Path::new(file)).join("::");
    assert_eq!(path("lib.rs"), "hv_hwspec");
    assert_eq!(path("main.rs"), "hv_hwspec");
    assert_eq!(path("paging.rs"), "hv_hwspec::paging");
    assert_eq!(path("paging/mod.rs"), "hv_hwspec::paging");
    assert_eq!(path("paging/spec.rs"), "hv_hwspec::paging::spec");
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
