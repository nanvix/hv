//! The persistent log region's address, which hvloader keeps in a UEFI variable from one boot to
//! the next, and where it places a new region (docs/architecture/crash-diagnostics.md).

use hv_abi::boot::{PAGE_SIZE, PERSISTENT_LOG_PAGES};

/// The region's size, in bytes.
pub const SIZE: u64 = PERSISTENT_LOG_PAGES * PAGE_SIZE;

/// The lowest address of a new region. Firmware allocates from the top of memory down, on every
/// boot, before hvloader runs again, so a region placed low keeps its contents across a warm reset.
/// The first 16 MiB, the ISA DMA zone, stay the root's.
pub const FLOOR: u64 = 16 << 20;

/// The variable's value for a region at `base`: the address, little-endian.
pub fn encode(base: u64) -> [u8; 8] {
    base.to_le_bytes()
}

/// The region's address in the variable's `value`: exactly 8 bytes that name a page other than
/// page 0, from which the region ends at or below `limit`, where the CPU's physical addresses end.
/// Anything else is `None`, since the variable outlives this boot's hvloader, and another loader
/// may have written it.
pub fn decode(value: &[u8], limit: u64) -> Option<u64> {
    let base = u64::from_le_bytes(value.try_into().ok()?);
    let end = base.checked_add(SIZE)?;
    (base != 0 && base.is_multiple_of(PAGE_SIZE) && end <= limit).then_some(base)
}

/// Where a new region goes: the lowest address at or above [`FLOOR`] from which it fits in one of
/// the `free` ranges, each a page-aligned base and a size in bytes.
pub fn lowest(free: impl IntoIterator<Item = (u64, u64)>) -> Option<u64> {
    free.into_iter()
        .filter_map(|(base, size)| {
            let start = base.max(FLOOR);
            (start.checked_add(SIZE)? <= base.checked_add(size)?).then_some(start)
        })
        .min()
}

#[cfg(test)]
mod tests;
