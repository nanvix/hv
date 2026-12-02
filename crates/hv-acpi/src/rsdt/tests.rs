use super::*;
use crate::testing::table;

#[test]
fn lists_32_bit_addresses() {
    let body = [0x7fb7_9000u32.to_le_bytes(), 0x7fb7_a000u32.to_le_bytes()].concat();
    let bytes = table(b"RSDT", 1, &body);
    let rsdt = Rsdt::parse(&bytes).unwrap();
    assert_eq!(rsdt.header().length, 44);
    assert_eq!(
        rsdt.entries().collect::<Vec<_>>(),
        [0x7fb7_9000, 0x7fb7_a000]
    );
}

#[test]
fn checks_the_signature() {
    assert_eq!(
        Rsdt::parse(&table(b"XSDT", 1, &[])).err(),
        Some(Error::Signature)
    );
}
