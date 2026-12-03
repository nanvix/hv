// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

/// tools/HvTools.psm1's Read-HvVersions, which tools/setup-windows.ps1 and the installers use, reads
/// only `[section]` headers and `key = "value"` pairs, and refuses the whole file otherwise.
#[test]
fn every_pin_is_a_string_in_a_section() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tools/versions.toml");
    let pins: toml::Table = toml::from_str(&fs::read_to_string(path).unwrap()).unwrap();
    for (section, pins) in &pins {
        let pins = (pins.as_table()).unwrap_or_else(|| panic!("{section} isn't a [section]"));
        for (key, value) in pins {
            assert!(
                value.is_str(),
                "[{section}] {key} = {value} isn't a string, which tools/HvTools.psm1 can't read"
            );
        }
    }
}
