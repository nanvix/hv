// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::gas::{SYSTEM_IO, SYSTEM_MEMORY};
use crate::testing::table;

/// An HPET table whose registers are at `address` in the address space `space_id`.
fn at(space_id: u8, address: u64) -> Hpet {
    let mut body = 0x8086_a201u32.to_le_bytes().to_vec();
    body.extend_from_slice(&[space_id, 64, 0, 0]);
    body.extend_from_slice(&address.to_le_bytes());
    body.extend_from_slice(&[1, 0x80, 0, 0]);
    Hpet::parse(&table(b"HPET", 1, &body)).unwrap()
}

#[test]
fn reads_the_timer_block() {
    let h = at(SYSTEM_MEMORY, 0xfed0_0000);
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

/// The registers are usable only in system memory, at a nonzero, 64-bit aligned address.
#[test]
fn gives_the_registers_in_memory() {
    assert_eq!(
        at(SYSTEM_MEMORY, 0xfed0_0000).registers(),
        Some(0xfed0_0000)
    );
    for (space_id, address) in [
        (SYSTEM_IO, 0xfed0_0000),
        (SYSTEM_MEMORY, 0),
        (SYSTEM_MEMORY, 0xfed0_0004),
    ] {
        assert_eq!(at(space_id, address).registers(), None, "{address:#x}");
    }
}

#[test]
fn rejects_a_short_table() {
    assert_eq!(
        Hpet::parse(&table(b"HPET", 1, &[0; 19])),
        Err(Error::Length)
    );
}
