// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory types that the MTRRs give the host's frames, and the memory type of the root's
//! mapping of each frame: the host physical-type map (docs/PLAN.md §4.3). On AMD's processors,
//! the MTRRs' types include SYSCFG's write-back default below TOP_MEM2.

use vstd::prelude::*;

use crate::root::Run;

#[cfg(verus_only)]
use crate::root::proofs::lemma_frames_between;
#[cfg(verus_only)]
use crate::root::spec::size;
#[cfg(verus_only)]
use hv_hwspec::memtype::{fixed_range_type, mtrr_memory_type, mtrr_type, variable_range_maps};
#[cfg(verus_only)]
use hv_hwspec::svm::mtrr::amd_mtrr_memory_type;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The end of physical addresses: MAXPHYADDR is at most 52 bits.
pub const PHYS_END: u64 = 0x10_0000_0000_0000;

/// SYSCFG's MtrrTom2En (bit 21) and Tom2ForceMemTypeWB (bit 22), and TOP_MEM2's address bits,
/// 51:23.
pub const TOM2_EN: u64 = 0x20_0000;

pub const TOM2_FORCE_WB: u64 = 0x40_0000;

pub const TOM2_ADDR: u64 = 0x000f_ffff_ff80_0000;

/// The end of the fixed ranges, which cover the first MiB.
pub const FIXED_END: u64 = 0x10_0000;

/// Where the memory above 4 GiB starts, which TOP_MEM2's write-back default covers.
pub const FOUR_GIB: u64 = 0x1_0000_0000;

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
    /// AMD's SYSCFG (C001_0010h), whose MtrrTom2En and Tom2ForceMemTypeWB make the default type of
    /// the memory from 4 GiB up to TOP_MEM2 WB; 0 on Intel's processors, which have neither.
    pub syscfg: u64,
    /// AMD's TOP_MEM2 (C001_001Dh): the end of the memory above 4 GiB, in bits 51:23.
    pub top_mem2: u64,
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
        pa < FIXED_END,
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
/// it undefined: [`hv_hwspec::svm::mtrr::amd_mtrr_memory_type`], which is
/// [`hv_hwspec::memtype::mtrr_memory_type`] where SYSCFG is 0, as hv passes on Intel's processors
/// (`proofs::lemma_intel`), so none of AMD's model reaches the root's EPT there.
pub fn mtrr_type_at(m: &MtrrValues, pa: u64) -> (r: Option<u8>)
    requires
        13 <= m.maxphyaddr <= 52,
    ensures
        r == spec::encoded(amd_mtrr_memory_type(m@, m.syscfg, m.top_mem2, pa)),
{
    let (any, uc, first, same, wt_wb) = scan(m, pa);
    proof {
        proofs::lemma_mtrr_type(m@, pa, any, uc, first, same, wt_wb);
        proofs::lemma_type_field(m.def_type);
        proofs::lemma_tom2(m@, m.syscfg, m.top_mem2, pa, any);
    }
    // AMD's write-back default below TOP_MEM2, which leaves the type undefined without
    // MtrrTom2En. The variable ranges override it, and the fixed ones lie below 4 GiB.
    if m.def_type & (1u64 << 11) != 0 && !any && pa >= FOUR_GIB && m.syscfg & TOM2_FORCE_WB != 0 {
        return if m.syscfg & TOM2_EN == 0 {
            None
        } else if pa < m.top_mem2 & TOM2_ADDR {
            Some(6)
        } else {
            encoding(m.def_type & 0xff)
        };
    }
    if m.def_type & (1u64 << 11) == 0 {
        Some(0)
    } else if pa < FIXED_END && m.def_type & (1u64 << 10) != 0 {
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

/// A range of frames that firmware describes: `pages` frames of `kind` from `start`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    pub start: u64,
    pub pages: u64,
    pub kind: Kind,
}

/// The end of the fixed range that holds `pa`, below 1 MiB.
fn fixed_end(pa: u64) -> (e: u64)
    requires
        pa < FIXED_END,
    ensures
        pa < e <= FIXED_END,
        e % 0x1000 == 0,
        forall|x: u64| pa <= x < e ==> spec::same_fixed(x, pa),
{
    proof {
        proofs::lemma_fixed_end(pa);
    }
    if pa < 0x8_0000 {
        (pa / 0x1_0000 + 1) * 0x1_0000
    } else if pa < 0xc_0000 {
        (pa / 0x4000 + 1) * 0x4000
    } else {
        (pa / 0x1000 + 1) * 0x1000
    }
}

/// The end of the addresses from `pa` that variable range `n`, valid and with a mask that selects
/// some bit of `field`, maps exactly when it maps `pa`. With a contiguous mask, as every range of a
/// power-of-two size has, the range is one aligned block in each period of addresses that agree
/// above the mask's highest bit, into which addresses fold, so this is where the block next starts
/// or ends: a small range then cuts runs only at its own edges. The period is 2^MAXPHYADDR bytes
/// where the mask reaches that far, and shorter where the root sees fewer address bits than the
/// processor has, and so writes a shorter mask. Otherwise, it's the end of the aligned block of the
/// size that the mask's lowest bit selects.
fn range_end(m: &MtrrValues, field: u64, n: usize, pa: u64) -> (e: u64)
    requires
        13 <= m.maxphyaddr <= 52,
        field == hv_hwspec::bits::mask((m.maxphyaddr - 1) as u64, 12),
        n < m.variable@.len(),
        m.variable@[n as int].1 & field != 0,
        pa < PHYS_END,
    ensures
        pa < e <= PHYS_END,
        e % 0x1000 == 0,
        forall|x: u64|
            pa <= x < e ==> #[trigger] spec::maps_at(m@, n as int, x) == spec::maps_at(
                m@,
                n as int,
                pa,
            ),
{
    let (base, mask) = m.variable[n];
    let mm = mask & field;
    let below = (mm - 1) & !mm;
    let top = mm | below;
    proof {
        proofs::lemma_top(mask, field, m.maxphyaddr);
    }
    if top & (top + 1) != 0 {
        proof {
            proofs::lemma_block_end(pa, mask, field, m.maxphyaddr);
            assert forall|x: u64| pa <= x < (pa | below) + 1 implies #[trigger] spec::maps_at(
                m@,
                n as int,
                x,
            ) == spec::maps_at(m@, n as int, pa) by {
                proofs::lemma_block(x, pa, mask, field);
            }
        }
        return (pa | below) + 1;
    }
    let start = base & mm;
    let off = pa & top;
    proof {
        proofs::lemma_contiguous(pa, base, mask, field, m.maxphyaddr);
    }
    let period = pa - off;
    let e = if off < start {
        period + start
    } else if off <= start + below {
        period + start + below + 1
    } else {
        period + top + 1
    };
    proof {
        proofs::lemma_fold(pa, pa, base, mask, field);
        proofs::lemma_in_block(off, start, mm, top);
        assert forall|x: u64| pa <= x < e implies #[trigger] spec::maps_at(m@, n as int, x)
            == spec::maps_at(m@, n as int, pa) by {
            proofs::lemma_fold(x, pa, base, mask, field);
            proofs::lemma_in_block((x - period) as u64, start, mm, top);
        }
    }
    e
}

/// The end of the block of addresses from `pa` to which the MTRRs give the memory type of `pa`:
/// the end of its fixed range, or the nearest end that [`range_end`] finds for a valid range.
/// Above the fixed ranges, the same variable ranges map the whole block.
fn boundary(m: &MtrrValues, field: u64, pa: u64) -> (b: u64)
    requires
        13 <= m.maxphyaddr <= 52,
        field == hv_hwspec::bits::mask((m.maxphyaddr - 1) as u64, 12),
        pa < PHYS_END,
    ensures
        pa < b <= PHYS_END,
        b % 0x1000 == 0,
        forall|x: u64|
            pa <= x < b ==> #[trigger] mtrr_memory_type(m@, x) == mtrr_memory_type(m@, pa),
        m.def_type & (1u64 << 11) != 0 && FIXED_END < b ==> forall|j: int, x: u64|
            0 <= j < m@.variable.len() && pa <= x < b ==> #[trigger] spec::maps_at(m@, j, x)
                == spec::maps_at(m@, j, pa),
{
    if m.def_type & (1u64 << 11) == 0 {
        return PHYS_END;
    }
    if pa < FIXED_END && m.def_type & (1u64 << 10) != 0 {
        let e = fixed_end(pa);
        proof {
            assert forall|x: u64| pa <= x < e implies #[trigger] mtrr_memory_type(m@, x)
                == mtrr_memory_type(m@, pa) by {
                proofs::lemma_same_fixed(m@, x, pa);
            }
        }
        return e;
    }
    let mut b = PHYS_END;
    let mut n: usize = 0;
    while n < m.variable.len()
        invariant
            field == hv_hwspec::bits::mask((m.maxphyaddr - 1) as u64, 12),
            13 <= m.maxphyaddr <= 52,
            pa < b <= PHYS_END,
            b % 0x1000 == 0,
            n <= m.variable@.len(),
            forall|j: int, x: u64|
                0 <= j < n && pa <= x < b ==> #[trigger] spec::maps_at(m@, j, x) == spec::maps_at(
                    m@,
                    j,
                    pa,
                ),
        decreases m.variable@.len() - n,
    {
        let mask = m.variable[n].1;
        if mask & (1u64 << 11) != 0 && mask & field != 0 {
            let end = range_end(m, field, n, pa);
            if end < b {
                b = end;
            }
        } else {
            proof {
                proofs::lemma_no_block(m@, n as int, pa, field);
            }
        }
        n += 1;
    }
    proof {
        assert forall|x: u64| pa <= x < b implies #[trigger] mtrr_memory_type(m@, x)
            == mtrr_memory_type(m@, pa) by {
            proofs::lemma_same_type(m@, pa, x);
        }
    }
    b
}

/// The end of the block of addresses from `pa` that lie on one side of 4 GiB and of TOP_MEM2,
/// where SYSCFG asks for TOP_MEM2's write-back default: the nearer of the two above `pa`, if
/// any. With the default off, the end of the addresses.
fn tom2_boundary(m: &MtrrValues, pa: u64) -> (b: u64)
    requires
        pa < PHYS_END,
    ensures
        pa < b <= PHYS_END,
        b % 0x1000 == 0,
        m.syscfg & TOM2_FORCE_WB != 0 && pa < FOUR_GIB ==> b <= FOUR_GIB,
        m.syscfg & TOM2_FORCE_WB != 0 && pa < m.top_mem2 & TOM2_ADDR ==> b <= m.top_mem2
            & TOM2_ADDR,
{
    if m.syscfg & TOM2_FORCE_WB == 0 {
        return PHYS_END;
    }
    let top = m.top_mem2 & TOM2_ADDR;
    proof {
        proofs::lemma_tom2_addr(m.top_mem2);
    }
    let mut b = PHYS_END;
    if pa < FOUR_GIB {
        b = FOUR_GIB;
    }
    if pa < top && top < b {
        b = top;
    }
    b
}

/// The run of frames of `region` from `start`, one of its frames, that the root's mappings give
/// the memory type of `start`'s frame: as far as the MTRRs give the same type, up to the
/// region's end, so that the root's EPT can map it with pages as large as its alignment allows.
pub fn run_at(m: &MtrrValues, region: &Region, start: u64) -> (r: Run)
    requires
        13 <= m.maxphyaddr <= 52,
        spec::region_ok(*region),
        region.start <= start < spec::region_end(*region),
        start % 0x1000 == 0,
    ensures
        r.start == start,
        r.pages > 0,
        start + size(r.pages) <= spec::region_end(*region),
        forall|pa: u64|
            start <= pa < start + size(r.pages) ==> #[trigger] spec::root_type(
                m@,
                m.syscfg,
                m.top_mem2,
                region.kind,
                pa,
            ) == r.memtype,
{
    let field = (u64::MAX >> (63 - (m.maxphyaddr - 1))) & (u64::MAX << 12u64);
    let end = region.start + region.pages * 0x1000;
    let t = memtype(region.kind, mtrr_type_at(m, start));
    let b = typed_boundary(m, field, start);
    let mut next = if b < end {
        b
    } else {
        end
    };
    while next < end && memtype(region.kind, mtrr_type_at(m, next)) == t
        invariant
            13 <= m.maxphyaddr <= 52,
            field == hv_hwspec::bits::mask((m.maxphyaddr - 1) as u64, 12),
            end == spec::region_end(*region),
            end <= PHYS_END,
            end % 0x1000 == 0,
            start < next <= end,
            next % 0x1000 == 0,
            forall|pa: u64|
                start <= pa < next ==> #[trigger] spec::root_type(
                    m@,
                    m.syscfg,
                    m.top_mem2,
                    region.kind,
                    pa,
                ) == t,
        decreases end - next,
    {
        let b = typed_boundary(m, field, next);
        let ghost from = next;
        next =
        if b < end {
            b
        } else {
            end
        };
        proof {
            assert forall|pa: u64| start <= pa < next implies #[trigger] spec::root_type(
                m@,
                m.syscfg,
                m.top_mem2,
                region.kind,
                pa,
            ) == t by {
                if pa >= from {
                    assert(amd_mtrr_memory_type(m@, m.syscfg, m.top_mem2, pa)
                        == amd_mtrr_memory_type(m@, m.syscfg, m.top_mem2, from));
                }
            }
        }
    }
    proof {
        lemma_frames_between(start, next);
    }
    Run { start, pages: (next - start) / 0x1000, memtype: t }
}

/// The end of the block of addresses from `pa` to which the MTRRs, with AMD's write-back default
/// below TOP_MEM2, give the memory type of `pa`: the nearer of [`boundary`] and
/// [`tom2_boundary`].
fn typed_boundary(m: &MtrrValues, field: u64, pa: u64) -> (b: u64)
    requires
        13 <= m.maxphyaddr <= 52,
        field == hv_hwspec::bits::mask((m.maxphyaddr - 1) as u64, 12),
        pa < PHYS_END,
    ensures
        pa < b <= PHYS_END,
        b % 0x1000 == 0,
        forall|x: u64|
            pa <= x < b ==> #[trigger] amd_mtrr_memory_type(m@, m.syscfg, m.top_mem2, x)
                == amd_mtrr_memory_type(m@, m.syscfg, m.top_mem2, pa),
{
    let b = boundary(m, field, pa);
    let c = tom2_boundary(m, pa);
    let e = if c < b {
        c
    } else {
        b
    };
    proof {
        assert forall|x: u64| pa <= x < e implies #[trigger] amd_mtrr_memory_type(
            m@,
            m.syscfg,
            m.top_mem2,
            x,
        ) == amd_mtrr_memory_type(m@, m.syscfg, m.top_mem2, pa) by {
            assert(mtrr_memory_type(m@, x) == mtrr_memory_type(m@, pa));
            proofs::lemma_same_amd(m@, m.syscfg, m.top_mem2, pa, x, b);
        }
    }
    e
}

} // verus!
