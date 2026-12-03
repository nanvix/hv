use super::{check_exit, first_missing, hv_toml, printable, version};

#[test]
fn hv_toml_boots_the_roots_kernel_with_its_cmdline() {
    // Both quotes would make a TOML serializer pick a multi-line string, which hvloader rejects.
    let cmdline = r#"root=PARTUUID=0f1e console=ttyS1,115200 hv.test="it's \b""#;
    let config = hvloader_core::config::parse(&hv_toml(cmdline).unwrap()).unwrap();
    assert_eq!(config.hv.image, r"\EFI\hv\hv.elf");
    assert_eq!(config.root.kernel, r"\EFI\hv\vmlinuz");
    assert_eq!(
        config.root.initrd.as_deref(),
        Some(r"\EFI\hv\initramfs.img")
    );
    assert_eq!(config.root.cmdline, cmdline);
    assert!(config.hv.unsafe_vtd_without_catch_all);
    assert!(hv_toml("console=ttyS1\nquiet").is_err());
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
    // STATUS_ACCESS_VIOLATION is odd too, but it's QEMU crashing, not the guest's isa-debug-exit.
    let crash = error(Some(0xc000_0005_u32.cast_signed()));
    assert!(
        crash.contains("QEMU failed (exit code 0xc0000005)"),
        "{crash}"
    );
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
