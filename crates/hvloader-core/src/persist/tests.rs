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

#[test]
fn places_a_new_region_as_low_as_it_fits_above_the_floor() {
    let free = [
        (0x1_0000_0000, 0x4000_0000),
        (0x1000, 0x9_e000),
        (0x10_0000, FLOOR - 0x10_0000 + SIZE),
        (0x7fe0_0000, 0x10_0000),
    ];
    assert_eq!(lowest(free), Some(FLOOR));
    // The range that crosses the floor is a page too small above it.
    let free = [
        (0x10_0000, FLOOR - 0x10_0000 + SIZE - PAGE_SIZE),
        (0x2000_0000, SIZE),
    ];
    assert_eq!(lowest(free), Some(0x2000_0000));
}

#[test]
fn places_no_region_without_room() {
    assert_eq!(lowest([]), None);
    assert_eq!(
        lowest([(0x1000, 0x9_e000), (0x2000_0000, SIZE - PAGE_SIZE)]),
        None
    );
    assert_eq!(lowest([(!(PAGE_SIZE - 1), 0x10_0000)]), None);
}
