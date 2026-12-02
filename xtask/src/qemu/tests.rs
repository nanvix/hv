use super::check_exit;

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
