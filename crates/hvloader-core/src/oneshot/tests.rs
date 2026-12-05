// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn reads_each_choice() {
    assert_eq!(Choice::parse(b"native"), Some(Choice::Native));
    assert_eq!(Choice::parse(b"native\n"), Some(Choice::Native));
    let longest = "hv-0123456789abcdefghijklmnopqrs";
    for name in ["release", "test-crash", "0", longest] {
        let line = format!("hv {name}\n");
        assert!(line.len() <= MAX_LEN, "{line}");
        let choice = Some(Choice::Hv(name.into()));
        assert_eq!(Choice::parse(line.as_bytes()), choice, "{line}");
        assert_eq!(Choice::parse(line.trim_end().as_bytes()), choice, "{line}");
    }
}

#[test]
fn reads_nothing_from_anything_else() {
    let lines: [&[u8]; 18] = [
        b"",
        b"\n",
        b"native\n\n",
        b"native\r\n",
        b"Native",
        b" native",
        b"native release",
        b"hv",
        b"hv ",
        b"hv  release",
        b"hv release debug",
        b"hv Release",
        b"hv -release",
        b"hv rel/ease",
        b"hv ..",
        b"hv rel\\ease",
        b"hv 0123456789abcdefghijklmnopqrstuvw",
        b"hv rel\xffease",
    ];
    for line in lines {
        assert_eq!(Choice::parse(line), None, "{}", line.escape_ascii());
    }
}

#[test]
fn refuses_windows_device_names() {
    for name in [
        "con", "prn", "aux", "nul", "com0", "com1", "com9", "lpt1", "lpt9",
    ] {
        assert_eq!(
            Choice::parse(format!("hv {name}").as_bytes()),
            None,
            "{name}"
        );
    }
    for name in ["cons", "com10", "lpt", "com-1", "nul1"] {
        let choice = Some(Choice::Hv(name.into()));
        assert_eq!(
            Choice::parse(format!("hv {name}").as_bytes()),
            choice,
            "{name}"
        );
    }
}

#[test]
fn names_the_variants_configuration() {
    assert_eq!(config("release"), r"\EFI\hv\v\release\hv.toml");
}
