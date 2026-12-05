// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Memory types: the MTRRs, the PAT, and how paging and EPT combine them (SDM Vol. 3A §5.9.2,
//! §14.5.2.2, §14.11, and §14.12; Vol. 3C §31.3.7). The model covers normal caching
//! (CR0.CD = 0, except where noted) and leaves out the SMRR and other range registers. On AMD
//! processors, it adds the override of the default type below TOP_MEM2 (`amd_mtrr_memory_type`),
//! and leaves out TOP_MEM, the IORRs, and the fixed ranges' RdMem and WrMem attributes.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::ept::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A memory type (Vol. 3A §14.3).
pub enum MemType {
    /// Uncacheable.
    Uc,
    /// Write combining.
    Wc,
    /// Write-through.
    Wt,
    /// Write-protected.
    Wp,
    /// Write-back.
    Wb,
    /// Uncached: UC, except that an MTRR type of WC or WP makes it WC (Table 14-7). Only the PAT
    /// encodes it.
    UcMinus,
}

/// The memory type that an MTRR, the default type, or an EPT memory-type field encodes
/// (Table 14-8, §31.3.7.2); the other values are reserved.
pub open spec fn mtrr_type(value: u64) -> Option<MemType> {
    match value {
        0 => Some(MemType::Uc),
        1 => Some(MemType::Wc),
        4 => Some(MemType::Wt),
        5 => Some(MemType::Wp),
        6 => Some(MemType::Wb),
        _ => None,
    }
}

/// The memory type that a PAT entry encodes: the MTRR encodings, and 7 for UC- (Table 14-10).
pub open spec fn pat_type(value: u64) -> Option<MemType> {
    if value == 7 {
        Some(MemType::UcMinus)
    } else {
        mtrr_type(value)
    }
}

/// The memory type that entry `index` of IA32_PAT selects: bits 8 * index + 7 : 8 * index
/// (§14.12.2, §14.12.3). Paging selects the index (`paging::Translation::pat_index`).
pub open spec fn pat_memory_type(pat: u64, index: u64) -> Option<MemType>
    recommends
        index < 8,
{
    pat_type((pat >> ((8 * index) as u64)) & 0xff)
}

/// The effective memory type of an access whose MTRR memory type is `mtrr` and whose PAT memory
/// type is `pat` (Table 14-7). With EPT, the EPT memory type takes the MTRR type's place.
pub open spec fn combine(mtrr: MemType, pat: MemType) -> MemType
    recommends
        !(mtrr is UcMinus),
{
    match pat {
        MemType::Uc => MemType::Uc,
        MemType::UcMinus => match mtrr {
            MemType::Wc | MemType::Wp => MemType::Wc,
            _ => MemType::Uc,
        },
        MemType::Wc => MemType::Wc,
        MemType::Wt => match mtrr {
            MemType::Uc | MemType::Wc => MemType::Uc,
            _ => MemType::Wt,
        },
        MemType::Wb => mtrr,
        MemType::Wp => match mtrr {
            MemType::Uc | MemType::Wc => MemType::Uc,
            _ => MemType::Wp,
        },
    }
}

/// The MTRRs of a logical processor (§14.11.2).
pub struct Mtrrs {
    /// IA32_MTRR_DEF_TYPE: the default memory type in bits 7:0, FE in bit 10, and E in bit 11.
    pub def_type: u64,
    /// The 11 fixed-range MTRRs in address order: IA32_MTRR_FIX64K_00000, IA32_MTRR_FIX16K_80000
    /// and _A0000, and IA32_MTRR_FIX4K_C0000 through _F8000.
    pub fixed: Seq<u64>,
    /// The pairs (IA32_MTRR_PHYSBASEn, IA32_MTRR_PHYSMASKn), for n below IA32_MTRRCAP.VCNT.
    pub variable: Seq<(u64, u64)>,
    /// MAXPHYADDR: the PhysBase and PhysMask fields are bits MAXPHYADDR-1:12.
    pub maxphyaddr: u64,
}

/// The fixed-range field that covers `pa` below 1 MByte: 8 ranges of 64 KBytes up to 80000H,
/// 16 of 16 KBytes up to C0000H, and 64 of 4 KBytes up to 100000H, in 8-bit fields, eight per
/// register (Table 14-9).
pub open spec fn fixed_range_type(m: Mtrrs, pa: u64) -> u64
    recommends
        pa < 0x10_0000,
{
    let a = pa as int;
    let i = if a < 0x8_0000 {
        a / 0x1_0000
    } else if a < 0xc_0000 {
        8 + (a - 0x8_0000) / 0x4000
    } else {
        24 + (a - 0xc_0000) / 0x1000
    };
    (m.fixed[i / 8] >> ((8 * (i % 8)) as u64)) & 0xff
}

/// Whether variable range `range`, a pair (IA32_MTRR_PHYSBASEn, IA32_MTRR_PHYSMASKn), maps `pa`:
/// its valid flag (bit 11 of the mask) is set, and `pa` AND PhysMask equals PhysBase AND PhysMask
/// (§14.11.2.3). PhysBase and PhysMask are bits MAXPHYADDR-1:12, so MAXPHYADDR is above 12.
pub open spec fn variable_range_maps(m: Mtrrs, range: (u64, u64), pa: u64) -> bool
    recommends
        13 <= m.maxphyaddr <= 52,
{
    let field = mask((m.maxphyaddr - 1) as u64, 12);
    bit(range.1, 11) && pa & range.1 & field == range.0 & range.1 & field
}

/// Whether a variable range that maps `pa` specifies the type encoding `t` (in bits 7:0 of its
/// IA32_MTRR_PHYSBASEn).
pub open spec fn variable_type(m: Mtrrs, pa: u64, t: u64) -> bool {
    exists|n: int|
        0 <= n < m.variable.len() && #[trigger] variable_range_maps(m, m.variable[n], pa) && bits(
            m.variable[n].0,
            7,
            0,
        ) == t
}

/// The memory type that the MTRRs give `pa`, or `None` where overlapping variable ranges leave
/// it undefined (§14.11.4.1).
pub open spec fn mtrr_memory_type(m: Mtrrs, pa: u64) -> Option<MemType> {
    if !bit(m.def_type, 11) {
        Some(MemType::Uc)
    } else if pa < 0x10_0000 && bit(m.def_type, 10) {
        mtrr_type(fixed_range_type(m, pa))
    } else if !exists|t: u64| #[trigger] variable_type(m, pa, t) {
        mtrr_type(bits(m.def_type, 7, 0))
    } else if variable_type(m, pa, 0) {
        Some(MemType::Uc)
    } else if exists|t: u64| #[trigger]
        variable_type(m, pa, t) && forall|u: u64| variable_type(m, pa, u) ==> u == t {
        mtrr_type(choose|t: u64| #[trigger] variable_type(m, pa, t))
    } else if forall|u: u64| #[trigger] variable_type(m, pa, u) ==> u == 4 || u == 6 {
        Some(MemType::Wt)
    } else {
        None
    }
}

/// The memory type that the MTRRs give `pa` on an AMD processor whose SYSCFG MSR (C001_0010h) is
/// `syscfg` and whose TOP_MEM2 MSR (C001_001Dh) is `top_mem2`, the top of memory above 4 GiB in
/// bits 51:23 (APM Vol. 2 §3.2.1, §7.9.4). With MtrrTom2En (bit 21), which enables TOP_MEM2, and
/// Tom2ForceMemTypeWB (bit 22), the default type of the memory from 4 GiB up to TOP_MEM2 is WB
/// "instead of the memory type defined by MTRRdefType[Type]", while the MTRRs are enabled ("For
/// this bit to have any effect, MTRRdefType[E] must be 1"). The variable ranges still override it:
/// "MTRR variable-range settings and PAT can be used to override this memory type". Everywhere
/// else, the type is `mtrr_memory_type`'s.
///
/// *Reading:* Tom2ForceMemTypeWB without MtrrTom2En, which leaves TOP_MEM2 disabled, makes the
/// range that it names undefined, so the model leaves the default type of the memory above 4 GiB
/// open there.
pub open spec fn amd_mtrr_memory_type(m: Mtrrs, syscfg: u64, top_mem2: u64, pa: u64) -> Option<
    MemType,
> {
    let tom2 = top_mem2 & mask(51, 23);
    let default = bit(m.def_type, 11) && !exists|t: u64| #[trigger] variable_type(m, pa, t);
    if bit(syscfg, 22) && default && 0x1_0000_0000 <= pa {
        if !bit(syscfg, 21) {
            None
        } else if pa < tom2 {
            Some(MemType::Wb)
        } else {
            mtrr_memory_type(m, pa)
        }
    } else {
        mtrr_memory_type(m, pa)
    }
}

/// The memory type used for accesses to the EPT paging structures that `eptp` locates: the EPTP
/// paging-structure memory type, UC (0) or WB (6), or UC with CR0.CD = 1 (§31.3.7.1). The other
/// encodings of EPTP bits 2:0 are reserved (Table 27-9).
pub open spec fn ept_structure_memory_type(cd: bool, eptp: u64) -> Option<MemType> {
    if cd {
        Some(MemType::Uc)
    } else {
        match bits(eptp, 2, 0) {
            0 => Some(MemType::Uc),
            6 => Some(MemType::Wb),
            _ => None,
        }
    }
}

/// The effective memory type of an access through EPT translation `t`, where `pat` is the
/// access's PAT memory type: WB while the guest's CR0.PG = 0, and otherwise the type that the
/// guest's IA32_PAT selects (§31.3.7.2). It's UC with CR0.CD = 1, the EPT memory type if the
/// leaf sets IPAT, and otherwise the EPT memory type combined with the PAT memory type. The MTRRs
/// have no effect.
pub open spec fn ept_memory_type(cd: bool, t: EptTranslation, pat: MemType) -> MemType
    recommends
        mtrr_type(t.memory_type) is Some,
{
    let ept_type = mtrr_type(t.memory_type)->0;
    if cd {
        MemType::Uc
    } else if t.ignore_pat {
        ept_type
    } else {
        combine(ept_type, pat)
    }
}

} // verus!
