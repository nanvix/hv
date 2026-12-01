use super::{check_exit, first_missing};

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
