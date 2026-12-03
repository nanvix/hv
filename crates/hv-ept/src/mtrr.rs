// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory types that the MTRRs give the host's frames, and the memory type of the root's
//! mapping of each frame: the host physical-type map (docs/PLAN.md §4.3).

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_hwspec::memtype::{fixed_range_type, mtrr_memory_type, mtrr_type, variable_range_maps};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The values of a processor's MTRRs, which hv-hwspec models as `memtype::Mtrrs`.
pub struct MtrrValues<'a> {
    /// IA32_MTRR_DEF_TYPE.
    pub def_type: u64,
    /// The 11 fixed-range MTRRs in address order, IA32_MTRR_FIX64K_00000 to
    /// IA32_MTRR_FIX4K_F8000.
    pub fixed: [u64; 11],
    /// The pairs (IA32_MTRR_PHYSBASEn, IA32_MTRR_PHYSMASKn), for n below IA32_MTRRCAP.VCNT.
    pub variable: &'a [(u64, u64)],
    /// MAXPHYADDR, from 13 to 52 bits.
    pub maxphyaddr: u64,
}

impl View for MtrrValues<'_> {
    type V = hv_hwspec::memtype::Mtrrs;

    open spec fn view(&self) -> Self::V {
        hv_hwspec::memtype::Mtrrs {
            def_type: self.def_type,
            fixed: self.fixed@,
            variable: self.variable@,
            maxphyaddr: self.maxphyaddr,
        }
    }
}

/// What firmware says a range of frames is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Ram,
    /// Firmware-reserved memory that the root may reach, such as ACPI tables and RMRRs.
    Reserved,
    Mmio,
}

/// The EPT memory type that the MTRR type field `t` encodes, if it encodes one.
fn encoding(t: u64) -> (r: Option<u8>)
    ensures
        r == spec::encoded(mtrr_type(t)),
{
    if t == 0 || t == 1 || t == 4 || t == 5 || t == 6 {
        Some(t as u8)
    } else {
        None
    }
}

/// The type field of the fixed-range MTRRs for `pa`, below 1 MiB.
fn fixed_field(m: &MtrrValues, pa: u64) -> (t: u64)
    requires
        pa < 0x10_0000,
    ensures
        t == fixed_range_type(m@, pa),
{
    let i = if pa < 0x8_0000 {
        pa / 0x1_0000
    } else if pa < 0xc_0000 {
        8 + (pa - 0x8_0000) / 0x4000
    } else {
        24 + (pa - 0xc_0000) / 0x1000
    };
    (m.fixed[(i / 8) as usize] >> (8 * (i % 8))) & 0xff
}

/// Whether variable range `n` maps `pa`, where `field` selects the bits of PhysBase and PhysMask.
fn maps(m: &MtrrValues, field: u64, n: usize, pa: u64) -> (r: bool)
    requires
        n < m.variable@.len(),
        field == hv_hwspec::bits::mask((m.maxphyaddr - 1) as u64, 12),
    ensures
        r == variable_range_maps(m@, m.variable@[n as int], pa),
{
    let (base, mask) = m.variable[n];
    mask & (1u64 << 11) != 0 && pa & mask & field == base & mask & field
}

/// The memory type that the MTRRs give `pa`, as an EPT memory type, or `None` where they leave
/// it undefined: [`hv_hwspec::memtype::mtrr_memory_type`].
pub fn mtrr_type_at(m: &MtrrValues, pa: u64) -> (r: Option<u8>)
    requires
        13 <= m.maxphyaddr <= 52,
    ensures
        r == spec::encoded(mtrr_memory_type(m@, pa)),
{
    let (any, uc, first, same, wt_wb) = scan(m, pa);
    proof {
        proofs::lemma_mtrr_type(m@, pa, any, uc, first, same, wt_wb);
        proofs::lemma_type_field(m.def_type);
    }
    if m.def_type & (1u64 << 11) == 0 {
        Some(0)
    } else if pa < 0x10_0000 && m.def_type & (1u64 << 10) != 0 {
        encoding(fixed_field(m, pa))
    } else if !any {
        encoding(m.def_type & 0xff)
    } else if uc {
        Some(0)
    } else if same {
        encoding(first)
    } else if wt_wb {
        Some(4)
    } else {
        None
    }
}

/// What the variable ranges that map `pa` are ([`spec::scanned`]): whether there's one, one of
/// type UC, whether they all have the type of the first, and whether they all have type WT or WB.
fn scan(m: &MtrrValues, pa: u64) -> (r: (bool, bool, u64, bool, bool))
    requires
        13 <= m.maxphyaddr <= 52,
    ensures
        spec::scanned(m@, pa, r.0, r.1, r.2, r.3, r.4),
{
    let field = (u64::MAX >> (63 - (m.maxphyaddr - 1))) & (u64::MAX << 12u64);
    let mut any = false;
    let mut uc = false;
    let mut first: u64 = 0;
    let mut same = true;
    let mut wt_wb = true;
    // Ranges that show what the flags say: one of type `first`, one of type UC, one of another
    // type than `first`, and one of neither type WT nor WB.
    let ghost mut a: int = 0;
    let ghost mut u: int = 0;
    let ghost mut d: int = 0;
    let ghost mut b: int = 0;
    let mut n: usize = 0;
    while n < m.variable.len()
        invariant
            field == hv_hwspec::bits::mask((m.maxphyaddr - 1) as u64, 12),
            n <= m.variable@.len(),
            any ==> 0 <= a < n && spec::maps_at(m@, a, pa) && spec::type_at(m@, a) == first,
            !any ==> forall|j: int| 0 <= j < n ==> !#[trigger] spec::maps_at(m@, j, pa),
            uc ==> 0 <= u < n && spec::maps_at(m@, u, pa) && spec::type_at(m@, u) == 0,
            !uc ==> forall|j: int|
                0 <= j < n && #[trigger] spec::maps_at(m@, j, pa) ==> spec::type_at(m@, j) != 0,
            same ==> forall|j: int|
                0 <= j < n && #[trigger] spec::maps_at(m@, j, pa) ==> spec::type_at(m@, j) == first,
            !same ==> 0 <= d < n && spec::maps_at(m@, d, pa) && spec::type_at(m@, d) != first,
            wt_wb ==> forall|j: int|
                0 <= j < n && #[trigger] spec::maps_at(m@, j, pa) ==> spec::type_at(m@, j) == 4
                    || spec::type_at(m@, j) == 6,
            !wt_wb ==> 0 <= b < n && spec::maps_at(m@, b, pa) && !(spec::type_at(m@, b) == 4
                || spec::type_at(m@, b) == 6),
        decreases m.variable@.len() - n,
    {
        if maps(m, field, n, pa) {
            let t = m.variable[n].0 & 0xff;
            proof {
                proofs::lemma_type_field(m.variable@[n as int].0);
            }
            if !any {
                first = t;
                proof {
                    a = n as int;
                }
            } else if t != first {
                same = false;
                proof {
                    d = n as int;
                }
            }
            any = true;
            if t == 0 {
                uc = true;
                proof {
                    u = n as int;
                }
            }
            if t != 4 && t != 6 {
                wt_wb = false;
                proof {
                    b = n as int;
                }
            }
        }
        n += 1;
    }
    proof {
        if any {
            assert(spec::maps_at(m@, a, pa));
        }
        if uc {
            assert(spec::maps_at(m@, u, pa));
        }
        if !same {
            assert(spec::maps_at(m@, d, pa));
        }
        if !wt_wb {
            assert(spec::maps_at(m@, b, pa));
        }
    }
    (any, uc, first, same, wt_wb)
}

/// The memory type of the root's mapping of a frame of `kind` whose MTRR type is `t`: for RAM and
/// reserved memory, the MTRR type, or UC where the MTRRs leave it undefined; for MMIO, the MTRR
/// type if it's UC or WC, and UC otherwise, as a cacheable type over MMIO is a firmware bug that
/// hv doesn't pass on.
pub fn memtype(kind: Kind, t: Option<u8>) -> (r: u8)
    ensures
        r == spec::memtype(kind, t),
{
    match kind {
        Kind::Mmio => if t == Some(1u8) {
            1
        } else {
            0
        },
        _ => t.unwrap_or(0),
    }
}

} // verus!
