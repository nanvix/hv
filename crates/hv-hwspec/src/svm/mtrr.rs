// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! AMD's extension of the MTRRs' default type (APM Vol. 2 §3.2.1, §7.7, §7.9.4): SYSCFG's
//! Tom2ForceMemTypeWB makes the default type of the memory from 4 GiB up to TOP_MEM2 WB.
//!
//! *Reading:* `memtype`'s model of the MTRRs, written from the SDM, gives the MTRRs' type on AMD
//! processors too. §7.7 gives the same fixed and variable ranges, the same MTRRdefType with its E
//! and FE flags, and the same rules for overlaps: the fixed ranges take precedence over the
//! variable ones, and among variable ranges, identical types stand, UC wins, WT wins over WB, and
//! any other overlap is undefined. So `amd_mtrr_memory_type` builds on `memtype::mtrr_memory_type`.
//! The type is only half of what AMD's processors make of an address, though: the fixed ranges'
//! RdMem and WrMem attributes, the IORRs, and TOP_MEM and TOP_MEM2 direct its reads and writes to
//! system memory or to memory-mapped I/O, and each combines with the type as Table 7-13 says, which
//! leaves some pairs undefined, such as WB on memory-mapped I/O or WP on system memory (§7.9.1,
//! §7.9.2, §7.9.4). The model leaves that routing out, and assumes that firmware's MTRRs form no
//! pair that Table 7-13 reserves. The override itself is an allowed pair: WB on system memory below
//! TOP_MEM2.
//!
//! The model leaves out TOP_MEM, TOP_MEM2's routing of accesses above it to memory-mapped I/O
//! (§7.9.4), the IORRs (§7.9.1 to §7.9.3), and the fixed ranges' RdMem and WrMem attributes, whose
//! extended type encodings SYSCFG enables (§3.2.1, §7.9.1). The fixed-range MTRRs are taken as
//! read: with SYSCFG's MtrrFixDramModEn (bit 19) clear, reads return RdMem and WrMem as 0 (§3.2.1),
//! so each byte holds its type alone, as `memtype` decodes it. With MtrrFixDramModEn set, a byte
//! with either attribute set decodes to no type, which the model leaves open (strict).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::memtype::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The memory type that the MTRRs give `pa` on an AMD processor whose SYSCFG MSR (C001_0010h) is
/// `syscfg` and whose TOP_MEM2 MSR (C001_001Dh) is `top_mem2`, the top of memory above 4 GiB in
/// bits 51:23 (§3.2.1, §7.9.4). With MtrrTom2En (bit 21), which enables TOP_MEM2, and
/// Tom2ForceMemTypeWB (bit 22), the default type of the memory from 4 GiB up to TOP_MEM2 is WB
/// "instead of the memory type defined by MTRRdefType[Type]", while the MTRRs are enabled ("For
/// this bit to have any effect, MTRRdefType[E] must be 1"). The variable ranges still override it:
/// "MTRR variable-range settings and PAT can be used to override this memory type". Everywhere
/// else, the type is `mtrr_memory_type`'s, and with Tom2ForceMemTypeWB clear, everywhere.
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

} // verus!
