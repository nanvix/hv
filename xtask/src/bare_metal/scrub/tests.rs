// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::line;

#[test]
fn drops_serials_asset_tags_uuids_and_macs() {
    let cases = [
        (
            "usb 1-2: SerialNumber: 0123456789AB",
            "usb 1-2: SerialNumber: <serial>",
        ),
        (
            "Capabilities: [100 v1] Device Serial Number 02-00-00-ff-ff-12-34-56",
            "Capabilities: [100 v1] Device Serial Number <serial>",
        ),
        (
            "E: ID_SERIAL_SHORT=XYZ0123456789",
            "E: ID_SERIAL_SHORT=<serial>",
        ),
        ("Asset Tag: LAB-0042", "Asset Tag: <asset tag>"),
        ("UUID: 01234567-89ab-cdef-0123-456789ABCDEF", "UUID: <uuid>"),
        (
            "link/ether 02:00:00:aa:bb:cc brd ff:ff:ff:ff:ff:ff",
            "link/ether <mac> brd <mac>",
        ),
        ("eth0: MAC 02-00-00-AA-BB-CC, up", "eth0: MAC <mac>, up"),
        ("MAC:02:00:00:aa:bb:cc", "MAC:<mac>"),
        ("UUID:01234567-89ab-cdef-0123-456789ABCDEF", "UUID:<uuid>"),
        ("addr 02:00:00:aa:bb:cc: link up", "addr <mac>: link up"),
        (
            r#"ATTRS{serial}=="SNX987654""#,
            r#"ATTRS{serial}=="<serial>"#,
        ),
        (
            "  iSerial                 3 SNX987654",
            "  iSerial                 <serial>",
        ),
    ];
    for (raw, scrubbed) in cases {
        assert_eq!(line(raw), scrubbed, "{raw}");
    }
}

#[test]
fn keeps_what_debugging_needs() {
    for kept in [
        "serial8250: ttyS0 at I/O 0x3f8 (irq = 4, base_baud = 115200) is a 16550A",
        "hv: error: hv refuses to start: VT-d unit 1 keeps firmware's invalidation queue on",
        "commit 0123456789abcdef0123456789abcdef01234567 at 12:34:56",
        "pci 0000:00:1f.3: [8086:1234] type 00 class 0x040300",
        "fe80::1, and 02:00:00:aa:bb:cc:dd, which is no MAC",
        "inet6 fe80::200:ff:fe00:1/64 and EUI-64 02-00-00-ff-fe-aa-bb-cc",
        "inet6 fe80::02:00:00:aa:bb:cc/64",
        "| `serialnumber` | native | - | up | passed | 0000 | - |",
        "Serial Number:",
    ] {
        assert_eq!(line(kept), kept);
    }
}
