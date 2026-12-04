// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's port I/O policy: the UART of hv's serial console, and the ACPI sleep requests.

use hv_partition::root::io::{Config, Outcome, Pm1, Smi, exits, handle};

/// The base ports of COM1 and COM2, the PC's legacy serial ports.
const COM1: u16 = 0x3f8;
const COM2: u16 = 0x2f8;

/// QEMU's q35: hv's console on COM1, PM1a_CNT at 604H (2 bytes), no PM1b, \_S5_ = (0, 0), and no
/// SMI command port.
const Q35: Config = Config {
    console: Some(COM1),
    pm1a: Some(Pm1 {
        port: 0x604,
        len: 2,
    }),
    pm1b: None,
    s5: Some((0, 0)),
    smi: None,
};

#[test]
fn exits_only_at_the_console_and_pm1_control() {
    for port in 0x3f8..=0x3ff {
        assert!(exits(port, &Q35), "{port:#x}");
    }
    for port in [0x0, 0x2f8, 0x3f7, 0x400, 0x600, 0x603, 0x606, 0xcf8, 0xffff] {
        assert!(!exits(port, &Q35), "{port:#x}");
    }
    assert!(exits(0x604, &Q35) && exits(0x605, &Q35));
    let serial_free = Config {
        console: None,
        ..Q35
    };
    assert!(!exits(0x3f8, &serial_free));
}

#[test]
fn the_console_reads_all_ones_and_drops_writes() {
    assert_eq!(handle(0x3fd, 1, None, false, &Q35), Outcome::Value(0xff));
    assert_eq!(handle(0x3fe, 2, None, false, &Q35), Outcome::Value(0xffff));
    assert_eq!(
        handle(0x3f6, 4, None, false, &Q35),
        Outcome::Value(0xffff_ffff)
    );
    assert_eq!(handle(0x3f8, 1, Some(0x41), false, &Q35), Outcome::Dropped);
    assert_eq!(handle(0x3f8, 1, Some(0x41), true, &Q35), Outcome::Gp);
}

#[test]
fn hv_owns_its_consoles_uart_on_any_com_port() {
    // hv.toml's `serial` puts hv's console on COM2: its UART is hv's, and COM1 is the root's.
    let com2 = Config {
        console: Some(COM2),
        ..Q35
    };
    for port in 0x2f8..=0x2ff {
        assert!(exits(port, &com2), "{port:#x}");
    }
    for port in [0x2f7, 0x300, 0x3f8, 0x3ff] {
        assert!(!exits(port, &com2), "{port:#x}");
    }
    assert_eq!(handle(0x2fd, 1, None, false, &com2), Outcome::Value(0xff));
    assert_eq!(
        handle(0x2f6, 4, None, false, &com2),
        Outcome::Value(0xffff_ffff)
    );
    assert_eq!(handle(0x2f8, 1, Some(0x41), false, &com2), Outcome::Dropped);
    assert_eq!(handle(0x2f8, 1, Some(0x41), true, &com2), Outcome::Gp);
    assert_eq!(handle(0x3f8, 1, Some(0x41), false, &com2), Outcome::Forward);
    assert_eq!(handle(0x3fd, 1, None, false, &com2), Outcome::Forward);
}

#[test]
fn sleep_requests_other_than_s5_are_dropped() {
    let cases = [
        (0x604, 2, 0x2000, Outcome::Forward),
        (0x604, 2, 0x2401, Outcome::Dropped),
        (0x604, 2, 0x2801, Outcome::Dropped),
        (0x605, 1, 0x24, Outcome::Dropped),
        (0x604, 1, 0x01, Outcome::Forward),
        (0x604, 2, 0x0401, Outcome::Forward),
        (0x602, 4, 0x2400_0000, Outcome::Dropped),
        (0x600, 4, 0x2400_0000, Outcome::Forward),
    ];
    for (port, size, value, outcome) in cases {
        assert_eq!(
            handle(port, size, Some(value), false, &Q35),
            outcome,
            "{port:#x} {value:#x}"
        );
    }
    assert_eq!(handle(0x604, 2, None, false, &Q35), Outcome::Forward);
    assert_eq!(handle(0x604, 2, Some(0x2000), true, &Q35), Outcome::Gp);
    // String I/O elsewhere is the root's own, and never exits by its filter.
    assert_eq!(handle(0x60, 1, None, true, &Q35), Outcome::Forward);
}

#[test]
fn an_access_that_wraps_past_ffffh_raises_gp() {
    // Every filter intercepts an access that wraps around to port 0. hv emulates no INS or OUTS,
    // and the ports that a plain IN or OUT reaches from 0 again could be ones that it polices, so
    // the root gets #GP for any of them.
    assert_eq!(handle(0xffff, 2, None, true, &Q35), Outcome::Gp);
    assert_eq!(handle(0xfffd, 4, Some(0), true, &Q35), Outcome::Gp);
    assert_eq!(handle(0xfffc, 4, None, true, &Q35), Outcome::Forward);
    assert_eq!(handle(0xffff, 2, None, false, &Q35), Outcome::Gp);
    assert_eq!(handle(0xfffc, 4, Some(0), false, &Q35), Outcome::Forward);
    // With a PM1 control register at port 0, a wrapping OUT would reach its SLP_EN byte.
    let low = Config {
        pm1a: Some(Pm1 { port: 0, len: 2 }),
        ..Q35
    };
    assert_eq!(
        handle(0xfffe, 4, Some(0x2400_0000), false, &low),
        Outcome::Gp
    );
    assert_eq!(handle(0, 2, Some(0x2400), false, &low), Outcome::Dropped);
    // So does one that touches the console's UART, wherever it is.
    let high = Config {
        console: Some(0xfff8),
        ..Q35
    };
    assert_eq!(handle(0xfffe, 4, None, false, &high), Outcome::Gp);
    assert_eq!(
        handle(0xfffc, 4, None, false, &high),
        Outcome::Value(0xffff_ffff)
    );
}

#[test]
fn without_s5_every_sleep_request_is_dropped() {
    let unknown = Config { s5: None, ..Q35 };
    assert_eq!(
        handle(0x604, 2, Some(0x2000), false, &unknown),
        Outcome::Dropped
    );
    assert_eq!(
        handle(0x604, 2, Some(0x0001), false, &unknown),
        Outcome::Forward
    );
}

#[test]
fn each_register_checks_its_own_s5_type() {
    let pch = Config {
        pm1b: Some(Pm1 {
            port: 0x804,
            len: 2,
        }),
        s5: Some((7, 5)),
        ..Q35
    };
    assert_eq!(
        handle(0x604, 2, Some(0x3c00), false, &pch),
        Outcome::Forward
    );
    assert_eq!(
        handle(0x804, 2, Some(0x3c00), false, &pch),
        Outcome::Dropped
    );
    assert_eq!(
        handle(0x804, 2, Some(0x3400), false, &pch),
        Outcome::Forward
    );
}

#[test]
fn s4bios_requests_at_the_smi_command_port_are_dropped() {
    // The APM control port at B2H, where S4BIOS_REQ is F2H; ACPI_ENABLE (F0H) and every other
    // command pass.
    let smm = Config {
        smi: Some(Smi {
            port: 0xb2,
            s4bios: 0xf2,
        }),
        ..Q35
    };
    assert!(exits(0xb2, &smm) && !exits(0xb3, &smm) && !exits(0xb2, &Q35));
    let cases = [
        (0xb2, 1, 0xf2, Outcome::Dropped),
        (0xb2, 1, 0xf0, Outcome::Forward),
        (0xb2, 2, 0x00f2, Outcome::Dropped),
        (0xb2, 2, 0xf200, Outcome::Forward),
        (0xb1, 2, 0xf200, Outcome::Dropped),
        (0xb0, 4, 0x00f2_0000, Outcome::Dropped),
        (0xb3, 1, 0xf2, Outcome::Forward),
    ];
    for (port, size, value, outcome) in cases {
        assert_eq!(
            handle(port, size, Some(value), false, &smm),
            outcome,
            "{port:#x} {value:#x}"
        );
    }
    assert_eq!(handle(0xb2, 1, None, false, &smm), Outcome::Forward);
    assert_eq!(handle(0xb2, 1, Some(0xf0), true, &smm), Outcome::Gp);
}
