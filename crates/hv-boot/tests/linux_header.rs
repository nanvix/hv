// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The setup-header parser against the headers of real kernels (`fixtures/linux`).

use hv_boot::linux::header::{self, Error, SETUP_SECTS, SetupHeader};

/// An image of `len` bytes with `header`, or as much of it as fits, at [`SETUP_SECTS`], where the
/// setup header starts: the parser reads nothing else.
fn image(header: &[u8], len: usize) -> Vec<u8> {
    let mut image = vec![0; len];
    let fits = header.len().min(len.saturating_sub(SETUP_SECTS));
    if fits > 0 {
        image[SETUP_SECTS..SETUP_SECTS + fits].copy_from_slice(&header[..fits]);
    }
    image
}

/// A header of these kernels, which differ only in the fields given.
fn header_with(
    code_offset: u64,
    code_size: u64,
    xloadflags: u16,
    alignment: u64,
    init_size: u64,
) -> SetupHeader {
    SetupHeader {
        code_offset,
        code_size,
        header_end: 0x26c,
        version: 0x020f,
        xloadflags,
        kernel_alignment: alignment,
        pref_address: 0x100_0000,
        init_size,
        cmdline_size: 0x7ff,
        initrd_addr_max: 0x7fff_ffff,
    }
}

const AZL4: &[u8] = include_bytes!("fixtures/linux/azl4-6.18.64-1.1.bin");

const AZL4_HV: &[u8] = include_bytes!("fixtures/linux/azl4-hv-6.18.64-1.1.bin");

const AZL3: &[u8] = include_bytes!("fixtures/linux/azl3-6.6.162.1-1.bin");

/// What the Azure Linux 4 kernel's header says.
fn azl4() -> SetupHeader {
    header_with(0x5000, 16_372_224, 0x7f, 0x20_0000, 0x3ea_9000)
}

#[test]
fn reads_real_kernels() {
    let kernels = [
        ("azl4", AZL4, 16_403_304, azl4()),
        (
            "azl4-hv",
            AZL4_HV,
            16_525_560,
            header_with(0x5000, 16_503_296, 0x7f, 0x20_0000, 0x3ea_b000),
        ),
        (
            "azl3",
            AZL3,
            15_260_008,
            header_with(0x4000, 15_233_024, 0x3b, 0x100_0000, 0x37c_f000),
        ),
    ];
    for (name, bytes, len, want) in kernels {
        assert_eq!(header::parse(&image(bytes, len)), Ok(want), "{name}");
    }
}

#[test]
fn rejects_a_real_header_in_a_truncated_image() {
    // The kernel's code: its setup, then `syssize` paragraphs.
    let setup = azl4().code_offset as usize;
    let code_end = setup + azl4().code_size as usize;
    let whole = image(AZL4, code_end);
    assert!(header::parse(&whole).is_ok());
    for len in [
        code_end - 1,
        setup,
        setup - 1,
        header::FIELDS_END - 1,
        0x100,
    ] {
        assert_eq!(
            header::parse(&whole[..len]),
            Err(Error::Truncated),
            "{len:#x}"
        );
    }
}
