// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Helpers for the unit tests.

extern crate std;

use std::vec::Vec;

/// OVMF's descriptor size: the 40-byte layout plus 8 bytes of padding.
pub const DESCRIPTOR_SIZE: u32 = 48;

/// A memory map of `DESCRIPTOR_SIZE`-byte descriptors, each `(memory type, physical start,
/// pages)`.
pub fn memory_map(descriptors: &[(u32, u64, u64)]) -> Vec<u8> {
    let mut map = Vec::new();
    for &(memory_type, physical_start, pages) in descriptors {
        let mut bytes = [0xa5; DESCRIPTOR_SIZE as usize];
        bytes[0..4].copy_from_slice(&memory_type.to_le_bytes());
        bytes[8..16].copy_from_slice(&physical_start.to_le_bytes());
        bytes[16..24].copy_from_slice(&0u64.to_le_bytes());
        bytes[24..32].copy_from_slice(&pages.to_le_bytes());
        bytes[32..40].copy_from_slice(&0xfu64.to_le_bytes());
        map.extend_from_slice(&bytes);
    }
    map
}
