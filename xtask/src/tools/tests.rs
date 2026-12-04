// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

/// tools/HvTools.psm1's Read-HvVersions, which tools/setup-windows.ps1 and the installers use, reads
/// a subset of TOML and refuses the whole file outside it. Each line is blank, a comment, a
/// `[section]` header, or a `key = "value"` pair whose value holds no `"` or `\`, and a header or a
/// pair may end with a comment. Whether `line` is in that subset.
fn in_subset(line: &str) -> bool {
    let name = |name: &str| {
        !name.is_empty()
            && (name.bytes()).all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    };
    let comment = |rest: &str| {
        let rest = rest.trim_start();
        rest.is_empty() || rest.starts_with('#')
    };
    let line = line.trim_start();
    if line.is_empty() || line.starts_with('#') {
        return true;
    }
    if let Some(header) = line.strip_prefix('[') {
        let header = header.split_once(']');
        return header.is_some_and(|(section, rest)| name(section) && comment(rest));
    }
    let Some((key, value)) = line.split_once('=') else {
        return false;
    };
    let value = value.trim_start().strip_prefix('"');
    let Some((value, rest)) = value.and_then(|value| value.split_once('"')) else {
        return false;
    };
    name(key.trim_end()) && !value.contains('\\') && comment(rest)
}

#[test]
fn every_line_of_the_pins_is_in_the_subset_that_hvtools_reads() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tools/versions.toml");
    let text = fs::read_to_string(path).unwrap();
    for (number, line) in text.lines().enumerate() {
        assert!(
            in_subset(line),
            "tools/versions.toml:{}: tools/HvTools.psm1 can't read `{line}`",
            number + 1
        );
    }
    // Read-HvVersions also refuses a pair before the first section, and keeps sections and keys in
    // hashtables, whose names compare without case: [OpenVMM] repeats [openvmm] there.
    let pins: toml::Table = toml::from_str(&text).unwrap();
    let mut sections = BTreeSet::new();
    for (section, pins) in &pins {
        let pins = (pins.as_table())
            .unwrap_or_else(|| panic!("tools/versions.toml: {section} is outside every section"));
        assert!(
            sections.insert(section.to_ascii_lowercase()),
            "tools/versions.toml: [{section}] repeats a section's name, ignoring case"
        );
        let mut keys = BTreeSet::new();
        for key in pins.keys() {
            assert!(
                keys.insert(key.to_ascii_lowercase()),
                "tools/versions.toml: [{section}] {key} repeats a key, ignoring case"
            );
        }
    }
}

#[test]
fn the_subset_is_read_hvversions_grammar() {
    for line in [
        "",
        "  # A comment",
        "[openvmm]",
        "[fuzz] # trailing",
        "rpm-release = \"2\"",
        "key=\"value\"# trailing",
    ] {
        assert!(in_subset(line), "{line}");
    }
    for line in [
        "rpm-release = 2",
        "rpm-release = '2'",
        "key = \"a\\\"b\"",
        "key = \"\"\"multi\"\"\"",
        "key = \"value\" trailing",
        "a.b = \"value\"",
        "[a.b]",
        "[[array]]",
        "key = [\"a\"]",
    ] {
        assert!(!in_subset(line), "{line}");
    }
}
