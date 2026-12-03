// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Fetching the bytes of a child's instruction, which the VMM decodes and emulates for MMIO
//! intercepts.
//!
//! hv fetches what an instruction fetch by the child itself could: through segmentation, then
//! translation in the child's paging mode with the access rights of an instruction fetch at its
//! CPL. The bytes stop at the first one that it can't fetch, without a fault: the VMM gets fewer
//! bytes, and fetches more itself if it needs them. The bytes are a best-effort copy of the
//! instruction that exited: the hardware may have fetched it through cached translations, and its
//! memory or the paging structures can change after the exit. hv walks the paging structures once
//! per 4-KByte page.

use vstd::prelude::*;

use crate::access::{Access, AccessKind, permitted};
use crate::bits::{bit, mask};
use crate::memory::{GpaReader, read_u8};
use crate::regs::{Features, Regs};
use crate::translate::{Mapping, walk};
use crate::translation::Translation;

#[cfg(verus_only)]
use hv_hwspec::linear;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The most bytes that an instruction has.
pub const MAX_INSTRUCTION_LEN: usize = 15;

/// The code segment register, as the VMCS guest-state area holds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeSegment {
    pub base: u64,
    /// The limit in bytes, with the granularity flag applied.
    pub limit: u32,
    /// CS.L: a 64-bit code segment.
    pub long: bool,
    /// CS.D: 32-bit default operand and address sizes.
    pub default_big: bool,
}

/// The bytes of an instruction that hv fetched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fetched {
    /// The bytes; those from `len` on are 0.
    pub bytes: [u8; MAX_INSTRUCTION_LEN],
    /// How many bytes hv fetched.
    pub len: usize,
}

/// The linear address of byte `i` of the instruction at `rip` in `cs`, or `None` if hv doesn't
/// fetch it: its offset in the code segment wraps around 2^64, or exceeds CS.limit outside
/// 64-bit mode.
pub fn byte_linear_addr(regs: &Regs, cs: &CodeSegment, rip: u64, i: u64) -> (la: Option<u64>)
    requires
        i < MAX_INSTRUCTION_LEN,
    ensures
        la == spec::byte_linear_addr(regs@, cs@, rip, i as int),
{
    if rip > u64::MAX - i {
        return None;
    }
    let offset = rip + i;
    if bit(regs.efer, 10) && cs.long && !cs.default_big {
        Some(offset)
    } else if offset > cs.limit as u64 {
        None
    } else {
        Some(((cs.base as u128 + offset as u128) % 0x1_0000_0000) as u64)
    }
}

/// Fetches up to 15 bytes of the instruction at `rip` in `cs`, for an instruction fetch at CPL 3
/// if `cpl3`, and at CPL 0 to 2 otherwise.
pub fn fetch<M: GpaReader>(
    mem: &M,
    features: &Features,
    regs: &Regs,
    cs: &CodeSegment,
    rip: u64,
    cpl3: bool,
) -> (r: Fetched)
    requires
        features.wf(),
    ensures
        r.len <= MAX_INSTRUCTION_LEN,
        forall|i: int|
            0 <= i < r.len ==> #[trigger] spec::fetched(mem, features@, regs@, cs@, rip, cpl3, i)
                == Some(r.bytes@[i]),
        forall|i: int| r.len <= i < MAX_INSTRUCTION_LEN ==> r.bytes@[i] == 0,
        r.len < MAX_INSTRUCTION_LEN ==> spec::fetched(
            mem,
            features@,
            regs@,
            cs@,
            rip,
            cpl3,
            r.len as int,
        ) is None || spec::walk_blocked(mem, features@, regs@, cs@, rip, r.len as int),
{
    let access = Access { kind: AccessKind::Execute, cpl3, implicit: false, ac: false };
    let paging = bit(regs.cr0, 31);
    let mut bytes = [0u8;MAX_INSTRUCTION_LEN];
    let mut cache: Option<(u64, Translation)> = None;
    let mut i: usize = 0;
    while i < MAX_INSTRUCTION_LEN
        invariant
            i <= MAX_INSTRUCTION_LEN,
            features.wf(),
            access@ == spec::fetch_access(cpl3),
            paging == !(linear::paging_kind(regs@) is Off),
            forall|j: int|
                0 <= j < i ==> #[trigger] spec::fetched(mem, features@, regs@, cs@, rip, cpl3, j)
                    == Some(bytes@[j]),
            forall|j: int| i <= j < MAX_INSTRUCTION_LEN ==> bytes@[j] == 0,
            cache matches Some((page, t)) ==> spec::cached(mem.mem(), features@, regs@, page, t),
        decreases MAX_INSTRUCTION_LEN - i,
    {
        let la = match byte_linear_addr(regs, cs, rip, i as u64) {
            Some(la) => la,
            None => return Fetched { bytes, len: i },
        };
        let gpa = if !paging {
            la & mask(31, 0)
        } else {
            let hit = match cache {
                Some((page, t)) => if page == la >> 12 {
                    Some(t)
                } else {
                    None
                },
                None => None,
            };
            let t = match hit {
                Some(t) => t,
                None => match walk(mem, features, regs, la) {
                    Ok(Mapping::Paged(t)) => {
                        proof {
                            proofs::lemma_cache(mem.mem(), features@, regs@, la, t);
                        }
                        cache = Some((la >> 12, t));
                        t
                    },
                    _ => return Fetched { bytes, len: i },
                },
            };
            if !permitted(features, regs, &t, &access) {
                return Fetched { bytes, len: i };
            }
            t.page | (la & mask(t.size.shift() - 1, 0))
        };
        let byte = match read_u8(mem, gpa) {
            Some(byte) => byte,
            None => return Fetched { bytes, len: i },
        };
        bytes[i] = byte;
        i += 1;
    }
    Fetched { bytes, len: i }
}

} // verus!
