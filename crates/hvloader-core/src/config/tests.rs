use super::*;

const MINIMAL: &str = "[hv]\nimage = '\\hv.elf'\n[root]\nkernel = '\\vmlinuz'\n";

/// Parses [`MINIMAL`] with `line` added to its `[hv]` table.
fn with_hv(line: &str) -> Hv {
    parse(&MINIMAL.replacen("[root]", &format!("{line}\n[root]"), 1))
        .unwrap()
        .hv
}

/// Checks that `text` fails on `line` with a message that starts with `message`.
fn rejects(text: &str, line: usize, message: &str) {
    let error = parse(text).unwrap_err();
    assert_eq!(error.line, line, "{text}");
    assert!(error.message.starts_with(message), "{text}: {error}");
}

#[test]
fn parses_a_full_configuration() {
    let text = r#"
# \EFI\hv\hv.toml
[hv]
image = '\EFI\hv\hv.elf'
log = "debug"
serial = "com2"          # "none" without a serial port
reserve_mib = 1_024
deposit_mib = 2048
partitions = 1024
panic_seconds = 0
unsafe_vtd_without_catch_all = true
unsafe_unlocked_platform = true

[root]
kernel = '\EFI\hv\vmlinuz'
initrd = "\\EFI\\hv\\initramfs.img"
cmdline = "root=PARTUUID=1234 ro console=ttyS1,115200"
"#;
    let expected = Config {
        hv: Hv {
            image: r"\EFI\hv\hv.elf".into(),
            log_level: LogLevel::DEBUG,
            serial_port: 0x2f8,
            reserve_mib: 1024,
            deposit_mib: Some(2048),
            partitions: 1024,
            panic_seconds: 0,
            unsafe_vtd_without_catch_all: true,
            unsafe_unlocked_platform: true,
        },
        root: Root {
            kernel: r"\EFI\hv\vmlinuz".into(),
            initrd: Some(r"\EFI\hv\initramfs.img".into()),
            cmdline: "root=PARTUUID=1234 ro console=ttyS1,115200".into(),
        },
    };
    assert_eq!(parse(text), Ok(expected.clone()));
    let windows = format!("\u{feff}{}", text.replace('\n', "\r\n"));
    assert_eq!(parse(&windows), Ok(expected), "a byte-order mark and CRLF");
}

#[test]
fn applies_defaults() {
    let config = parse(MINIMAL).unwrap();
    assert_eq!(config.hv.log_level, LogLevel::INFO);
    assert_eq!(config.hv.serial_port, 0x3f8);
    assert_eq!(config.hv.reserve_mib, 256);
    assert_eq!(config.hv.deposit_mib, None);
    assert_eq!(config.hv.partitions, 256);
    assert_eq!(config.hv.panic_seconds, 30);
    assert!(!config.hv.unsafe_vtd_without_catch_all);
    assert!(!config.hv.unsafe_unlocked_platform);
    assert_eq!(config.root.initrd, None);
    assert_eq!(config.root.cmdline, "");
}

#[test]
fn maps_names_to_values() {
    assert_eq!(with_hv("serial = 'com1'").serial_port, 0x3f8);
    assert_eq!(with_hv("serial = 'com3'").serial_port, 0x3e8);
    assert_eq!(with_hv("serial = 'com4'").serial_port, 0x2e8);
    assert_eq!(with_hv("serial = 'none'").serial_port, 0);
    assert_eq!(with_hv("log = 'error'").log_level, LogLevel::ERROR);
    assert_eq!(with_hv("log = 'warn'").log_level, LogLevel::WARN);
    assert_eq!(with_hv("log = 'trace'").log_level, LogLevel::TRACE);
}

#[test]
fn rejects_unknown_and_repeated_names() {
    rejects("[boot]", 1, "unknown table `[boot]`");
    rejects("[hv]\n[root]\n[hv]", 3, "duplicate table `[hv]`");
    rejects("image = '\\hv.elf'", 1, "unknown key `image`");
    rejects("[hv]\nimgae = '\\hv.elf'", 2, "unknown key `hv.imgae`");
    rejects("[root]\nlog = 'info'", 2, "unknown key `root.log`");
    rejects(
        "[hv]\nlog = 'info'\nlog = 'warn'",
        3,
        "duplicate key `hv.log`",
    );
}

#[test]
fn rejects_invalid_values() {
    rejects(
        "[hv]\nimage = 'hv.elf'",
        2,
        "`hv.image` must be an absolute",
    );
    rejects("[hv]\nimage = '\\'", 2, "`hv.image` must be an absolute");
    rejects("[root]\ninitrd = 1", 2, "`root.initrd` must be an absolute");
    rejects("[root]\ncmdline = 1", 2, "`root.cmdline` must be a string");
    rejects("[hv]\nserial = 'ttyS0'", 2, "`hv.serial` must be \"com1\"");
    rejects("[hv]\nlog = 3", 2, "`hv.log` must be \"error\"");
    rejects("[hv]\nreserve_mib = 0", 2, "`hv.reserve_mib` must be");
    rejects(
        "[hv]\nreserve_mib = 4294967296",
        2,
        "`hv.reserve_mib` must be",
    );
    rejects("[hv]\nreserve_mib = '256'", 2, "`hv.reserve_mib` must be");
    rejects("[hv]\ndeposit_mib = 0", 2, "`hv.deposit_mib` must be");
    for value in ["1", "'true'", "True"] {
        rejects(
            &format!("[hv]\nunsafe_vtd_without_catch_all = {value}"),
            2,
            "",
        );
        rejects(&format!("[hv]\nunsafe_unlocked_platform = {value}"), 2, "");
    }
    assert!(!with_hv("unsafe_vtd_without_catch_all = false").unsafe_vtd_without_catch_all);
    assert!(!with_hv("unsafe_unlocked_platform = false").unsafe_unlocked_platform);
    rejects("[hv]\nimage = '\\x", 2, "unterminated string");
}

#[test]
fn caps_deposits_by_the_reserve() {
    assert_eq!(with_hv("deposit_mib = 65536").deposit_mib, Some(65536));
    let config = with_hv("reserve_mib = 64\ndeposit_mib = 16384");
    assert_eq!(config.deposit_mib, Some(16384));
    let too_large = MINIMAL.replacen("[root]", "deposit_mib = 65537\n[root]", 1);
    rejects(
        &too_large,
        0,
        "`hv.deposit_mib` must be at most 65536 MiB, 256 times",
    );
    let too_large = MINIMAL.replacen("[root]", "reserve_mib = 64\ndeposit_mib = 16385\n[root]", 1);
    rejects(
        &too_large,
        0,
        "`hv.deposit_mib` must be at most 16384 MiB, 256 times",
    );
}

#[test]
fn bounds_the_partitions_and_reserves_for_them() {
    assert_eq!(with_hv("partitions = 1").partitions, 1);
    assert_eq!(with_hv("partitions = 16384").partitions, 16384);
    for value in ["0", "16385", "'256'"] {
        let text = MINIMAL.replacen("[root]", &format!("partitions = {value}\n[root]"), 1);
        rejects(
            &text,
            3,
            "`hv.partitions` must be an integer from 1 to 16384",
        );
    }
    // 256 partitions take 12800 KiB, and 3 take 150 KiB, which rounds up to 38 pages.
    assert_eq!(
        parse(MINIMAL).unwrap().hv.reserve(),
        (256 << 20) + (12800 << 10)
    );
    let config = with_hv("reserve_mib = 64\npartitions = 3");
    assert_eq!(config.reserve(), (64 << 20) + 38 * 4096);
}

#[test]
fn rejects_missing_keys() {
    rejects("[root]\nkernel = '\\vmlinuz'", 0, "missing key `hv.image`");
    rejects("[hv]\nimage = '\\hv.elf'", 0, "missing key `root.kernel`");
}

#[test]
fn bounds_the_panic_delay() {
    assert_eq!(with_hv("panic_seconds = 0").panic_seconds, 0);
    assert_eq!(with_hv("panic_seconds = 65535").panic_seconds, 65535);
    for value in ["65536", "1_000_000", "'30'"] {
        let text = MINIMAL.replacen("[root]", &format!("panic_seconds = {value}\n[root]"), 1);
        rejects(
            &text,
            3,
            "`hv.panic_seconds` must be an integer from 0 to 65535",
        );
    }
}

#[test]
fn describes_errors() {
    let error = parse("[hv]\nlog = 'loud'").unwrap_err().to_string();
    let levels = "\"error\", \"warn\", \"info\", \"debug\", or \"trace\"";
    assert_eq!(error, format!("line 2: `hv.log` must be {levels}"));
    assert_eq!(parse("").unwrap_err().to_string(), "missing key `hv.image`");
}
