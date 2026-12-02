use super::scenario::Scenario;
use super::{check_exit, first_missing, printable, version};

#[test]
fn hv_features_are_feature_names_in_order() {
    let parse = |features: &str| {
        Scenario::parse(&format!(
            "timeout-secs = 1\ndebug-exit = 0x11\nhv-features = {features}\n"
        ))
    };
    let scenario = parse(r#"["test-ud", "test-pf", "test-ud"]"#).unwrap();
    assert_eq!(scenario.hv_features, ["test-pf", "test-ud"]);
    for features in [r#"[""]"#, r#"["test-ud,test-pf"]"#, r#"[" test-ud"]"#] {
        let Err(error) = parse(features) else {
            panic!("{features} parsed");
        };
        assert!(error.to_string().contains("isn't the name"), "{error}");
    }
}

#[test]
fn exit_codes_map_to_outcomes() {
    assert!(check_exit(Some(0x21), 0x10).is_ok());
    let error = |code| check_exit(code, 0x10).unwrap_err().to_string();
    assert!(
        error(Some(0x23)).contains("wrote 0x11"),
        "{}",
        error(Some(0x23))
    );
    assert!(error(Some(0)).contains("without writing"));
    assert!(error(Some(1)).contains("QEMU failed"));
    assert!(error(None).contains("QEMU failed"));
}

#[test]
fn markers_must_appear_in_order() {
    let markers = ["hvloader: started".to_owned(), "hv: BootInfo".to_owned()];
    let log = "BdsDxe: starting\r\nhvloader: started\r\nhv: BootInfo v1\r\n";
    assert_eq!(first_missing(log, &markers), None);
    let reversed = "hv: BootInfo v1\r\nhvloader: started\r\n";
    assert_eq!(first_missing(reversed, &markers), Some("hv: BootInfo"));
    assert_eq!(first_missing("", &markers[..1]), Some("hvloader: started"));
    assert_eq!(first_missing("", &[]), None);
}

#[test]
fn release_candidates_count_as_their_release() {
    let release = "QEMU emulator version 11.1.0 (v11.1.0-12130-ge470268ff4)\nCopyright";
    assert_eq!(version(release), Some((11, 1)));
    assert_eq!(
        version("QEMU emulator version 11.1.90 (v11.2.0-rc0)"),
        Some((11, 2))
    );
    assert_eq!(
        version("QEMU emulator version 10.2.1 (Debian 1:10.2.1+ds-1)"),
        Some((10, 2))
    );
    assert_eq!(version("qemu: unknown option"), None);
}

#[test]
fn printable_drops_escape_sequences_and_controls() {
    let cases = [
        ("\x1b[0m\x1b[1;37;40mBdsDxe\x1b[2J: ok", "BdsDxe: ok"),
        ("before\x1b(Bafter", "beforeafter"),
        ("\x1b]0;OVMF\x07title, \x1b]2;OVMF\x1b\\gone", "title, gone"),
        ("\x1bPq#0;2;0;0;0\x1b\\dcs", "dcs"),
        ("\x1b7saved\x1b8\t\r", "saved"),
        ("unterminated \x1b]0;title", "unterminated "),
        ("trailing \x1b", "trailing "),
    ];
    for (line, text) in cases {
        assert_eq!(printable(line), text, "{line:?}");
    }
}
