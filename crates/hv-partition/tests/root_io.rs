// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's port I/O policy: the UART of hv's serial console, the ACPI sleep requests, and the
//! configuration ports where hv hides PCI functions.

use hv_partition::root::io::{Config, Outcome, PciOutcome, Pm1, Smi, config, exits, handle};

/// The base ports of COM1 and COM2, the PC's legacy serial ports.
const COM1: u16 = 0x3f8;
const COM2: u16 = 0x2f8;

/// QEMU's q35: hv's console on COM1, PM1a_CNT at 604H (2 bytes), no PM1b, \_S5_ = (0, 0), no
/// SMI command port, and no function that hv hides.
const Q35: Config = Config {
    console: Some(COM1),
    pm1a: Some(Pm1 {
        port: 0x604,
        len: 2,
    }),
    pm1b: None,
    s5: Some((0, 0)),
    smi: None,
    hidden: &[],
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
        // The first byte, by a sleep control register's format, whose port a FADT may give there.
        (0x604, 1, 0x20, Outcome::Forward),
        (0x604, 1, 0x24, Outcome::Dropped),
        (0x604, 2, 0x0034, Outcome::Dropped),
        (0x603, 2, 0x2400, Outcome::Dropped),
        (0x601, 4, 0x2400_0000, Outcome::Dropped),
        (0x604, 1, 0x1c, Outcome::Forward),
        (0x606, 1, 0x24, Outcome::Forward),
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

/// A normal root's writes to PM1 control pass, but for a sleep state other than S5. Linux makes them
/// in ACPICA (`acpi_hw_register_write` and `acpi_hw_legacy_sleep`, Linux 6.12): it reads the
/// register, whose reserved bits read as 0 (ACPI 6.5 §4.6.1), changes a bit of the first byte, or
/// SLP_TYP and then SLP_EN, and writes the other bits back as it read them, as one word or
/// doubleword, or byte by byte, as the FADT's access size says.
#[test]
fn a_normal_roots_writes_to_pm1_control_pass() {
    const SCI_EN: u32 = 1 << 0;
    const BM_RLD: u32 = 1 << 1;
    const GBL_RLS: u32 = 1 << 2;
    const SLP_EN: u32 = 1 << 13;
    let slp_typ = |kind: u32| kind << 10;
    let intel = Config {
        pm1a: Some(Pm1 {
            port: 0x1804,
            len: 2,
        }),
        s5: Some((7, 0)),
        ..Q35
    };
    // All of the write's parts pass.
    let passes = |value: u32| {
        let out = |port, size, value| handle(port, size, Some(value), false, &intel);
        let passed = [
            out(0x1804, 2, value) == Outcome::Forward,
            out(0x1804, 4, value) == Outcome::Forward,
            out(0x1804, 1, value & 0xff) == Outcome::Forward
                && out(0x1805, 1, value >> 8) == Outcome::Forward,
        ];
        assert!(passed == [true; 3] || passed == [false; 3], "{value:#x}");
        passed[0]
    };
    // What it reads: ACPI on, with the sleep type of an earlier write still there, or without.
    for read in [SCI_EN, SCI_EN | BM_RLD, SCI_EN | slp_typ(7)] {
        for value in [read, read ^ BM_RLD, read | GBL_RLS] {
            assert!(passes(value), "{value:#x}");
        }
        let sleep = |kind| (read & !(slp_typ(7) | SLP_EN)) | slp_typ(kind);
        assert!(passes(sleep(7)) && passes(sleep(7) | SLP_EN));
        assert!(passes(sleep(5)) && !passes(sleep(5) | SLP_EN));
    }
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
fn commands_at_the_smi_command_port_go_to_hvs_glue_but_for_s4bios() {
    // The APM control port at B2H, where S4BIOS_REQ is F2H; hv's glue makes ACPI_ENABLE (F0H) and
    // every other command, and every read.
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
        (0xb2, 1, 0xf0, Outcome::Smi),
        (0xb2, 2, 0x00f2, Outcome::Dropped),
        (0xb2, 2, 0xf200, Outcome::Smi),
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
    assert_eq!(handle(0xb2, 1, None, false, &smm), Outcome::Smi);
    assert_eq!(handle(0xaf, 4, None, false, &smm), Outcome::Smi);
    assert_eq!(handle(0xb2, 1, Some(0xf0), true, &smm), Outcome::Gp);
    // Next to the configuration ports, an access that touches both raises #GP, since hv's glue would
    // forward it under the configuration lock.
    let close = Config {
        smi: Some(Smi {
            port: 0xcfb,
            s4bios: 0xf2,
        }),
        hidden: IOMMUS,
        ..Q35
    };
    assert_eq!(handle(0xcfb, 1, Some(0), false, &close), Outcome::Smi);
    assert_eq!(handle(0xcfb, 2, Some(0), false, &close), Outcome::Gp);
    assert_eq!(handle(0xcf8, 4, None, false, &close), Outcome::Gp);
    assert_eq!(handle(0xcfc, 4, None, false, &close), Outcome::Config);
}

/// The functions that hv hides: AMD's IOMMU at 00:00.2, and QEMU's amd-iommu at 00:02.0.
const IOMMUS: &[u16] = &[0x0002, 0x0010];

#[test]
fn the_configuration_ports_exit_only_where_hv_hides_functions() {
    let amd = Config {
        hidden: IOMMUS,
        ..Q35
    };
    for port in [0xcf8, 0xcfc, 0xcfd, 0xcfe, 0xcff] {
        assert!(exits(port, &amd) && !exits(port, &Q35), "{port:#x}");
    }
    // The rest of CONFIG_ADDRESS's dword, the reset register at CF9H among them, stays native.
    for port in [0xcf7, 0xcf9, 0xcfa, 0xcfb, 0xd00] {
        assert!(!exits(port, &amd), "{port:#x}");
    }
    // hv's glue completes every access that touches them, and string I/O there raises #GP.
    let configured = [
        (0xcf8, 4, Some(0x8000_1000)),
        (0xcfe, 2, None),
        (0xcf8, 1, None),
    ];
    for (port, size, write) in configured {
        assert_eq!(handle(port, size, write, false, &amd), Outcome::Config);
    }
    assert_eq!(handle(0xcf9, 1, Some(0x06), false, &amd), Outcome::Forward);
    assert_eq!(handle(0xcfc, 4, None, true, &amd), Outcome::Gp);
    assert_eq!(handle(0xcfc, 4, None, false, &Q35), Outcome::Forward);
}

#[test]
fn a_hidden_function_reads_all_ones_and_drops_writes() {
    // CONFIG_ADDRESS, enabled, for register 0 of 00:02.0.
    let iommu = 0x8000_1000;
    let latched = config(0, 0xcf8, 4, Some(iommu), IOMMUS);
    assert_eq!(latched, PciOutcome::Latch(iommu));
    assert_eq!(
        config(iommu, 0xcf8, 4, None, IOMMUS),
        PciOutcome::Value(iommu)
    );
    let ones = [
        (0xcfc, 4, 0xffff_ffff),
        (0xcfe, 2, 0xffff),
        (0xcff, 1, 0xff),
    ];
    for (port, size, value) in ones {
        assert_eq!(
            config(iommu, port, size, None, IOMMUS),
            PciOutcome::Value(value)
        );
    }
    assert_eq!(
        config(iommu | 4, 0xcfc, 4, Some(0), IOMMUS),
        PciOutcome::Dropped
    );
    // AMD's extended register bits (27:24) and the register don't change the function.
    let extended = iommu | 0x0f00_00fc;
    assert_eq!(
        config(extended, 0xcfc, 4, None, IOMMUS),
        PciOutcome::Value(0xffff_ffff)
    );
    // Another function, the same one without the enable bit, and the rest of CONFIG_ADDRESS's
    // dword are forwarded.
    let forwarded = [
        (0x8000_0800, 0xcfc, 4),
        (iommu & !(1 << 31), 0xcfc, 4),
        (iommu, 0xcf8, 1),
        (iommu, 0xcf8, 2),
    ];
    for (address, port, size) in forwarded {
        let o = config(address, port, size, Some(0), IOMMUS);
        assert_eq!(o, PciOutcome::Forward, "{address:#x} {port:#x}");
    }
}
