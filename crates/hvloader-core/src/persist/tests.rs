use super::*;

/// Where a CPU with 39-bit physical addresses stops.
const LIMIT: u64 = 1 << 39;

#[test]
fn reads_back_a_saved_address() {
    for base in [0x1000, 0x7fe0_0000, 0x1_2345_6000, LIMIT - SIZE] {
        assert_eq!(decode(&encode(base), LIMIT), Some(base), "{base:#x}");
    }
}

#[test]
fn rejects_a_value_that_isnt_8_bytes() {
    let value = encode(0x7fe0_0000);
    assert_eq!(decode(&[], LIMIT), None);
    assert_eq!(decode(&value[..7], LIMIT), None);
    assert_eq!(decode(&[value.as_slice(), &[0]].concat(), LIMIT), None);
}

#[test]
fn rejects_an_address_that_cant_hold_the_region() {
    for base in [
        0,
        0x7fe0_0800,
        LIMIT - SIZE + PAGE_SIZE,
        LIMIT,
        !(PAGE_SIZE - 1),
    ] {
        assert_eq!(decode(&encode(base), LIMIT), None, "{base:#x}");
    }
}
