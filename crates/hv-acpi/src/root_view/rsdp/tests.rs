use super::*;

fn firmware(revision: u8) -> Rsdp {
    Rsdp {
        oem_id: *b"BOCHS ",
        revision,
        rsdt_address: 0x7fb7_d074,
        xsdt_address: (revision >= 2).then_some(0x7fb7_d0e8),
    }
}

#[test]
fn the_root_rsdp_leads_to_the_root_tables() {
    for revision in [0, 2] {
        let mut out = [0xcc; 40];
        write_rsdp(&firmware(revision), 0x1040, 0x1000, &mut out, 2);
        assert!(out[..2].iter().chain(&out[38..]).all(|&b| b == 0xcc));
        let expected = Rsdp {
            rsdt_address: 0x1040,
            xsdt_address: (revision >= 2).then_some(0x1000),
            ..firmware(revision)
        };
        assert_eq!(Rsdp::parse(&out[2..38]), Ok(expected));
        assert_eq!(Rsdp::parse(&out[2..22]).is_ok(), revision < 2);
    }
}
