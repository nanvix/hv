// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::gas::SYSTEM_MEMORY;
use crate::testing::table;

#[test]
fn reads_the_timer_block() {
    let mut body = 0x8086_a201u32.to_le_bytes().to_vec();
    body.extend_from_slice(&[SYSTEM_MEMORY, 64, 0, 0]);
    body.extend_from_slice(&0xfed0_0000u64.to_le_bytes());
    body.extend_from_slice(&[1, 0x80, 0, 0]);
    let h = Hpet::parse(&table(b"HPET", 1, &body)).unwrap();
    assert_eq!(h.event_timer_block_id, 0x8086_a201);
    let base = GenericAddress {
        space_id: SYSTEM_MEMORY,
        bit_width: 64,
        bit_offset: 0,
        access_size: 0,
        address: 0xfed0_0000,
    };
    assert_eq!(h.base_address, base);
    assert_eq!(
        (h.hpet_number, h.min_clock_tick, h.page_protection),
        (1, 0x80, 0)
    );
}

#[test]
fn rejects_a_short_table() {
    assert_eq!(
        Hpet::parse(&table(b"HPET", 1, &[0; 19])),
        Err(Error::Length)
    );
}
