// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::check_name;

#[test]
fn names_are_file_names_on_any_os() {
    for name in [
        "probe",
        "hv-release",
        "0",
        "a-b-c",
        "lpt",
        "com0",
        "lpt0",
        "com10",
        "console",
        "x".repeat(32).as_str(),
    ] {
        assert!(check_name("step", name).is_ok(), "{name:?}");
    }
    for name in [
        "",
        "-probe",
        "Probe",
        "hv_release",
        "a.b",
        "é",
        "x".repeat(33).as_str(),
    ] {
        let error = check_name("step", name).unwrap_err().to_string();
        assert!(error.contains("invalid step name"), "{name:?}: {error}");
    }
    for name in ["con", "prn", "aux", "nul", "com1", "com9", "lpt1", "lpt9"] {
        let error = check_name("test", name).unwrap_err().to_string();
        assert!(error.contains("device name"), "{name:?}: {error}");
    }
}
