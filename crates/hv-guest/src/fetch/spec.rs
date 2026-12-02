// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which instruction bytes hv fetches.

use hv_hwspec::addr::{AccessKind, PhysMem};
use hv_hwspec::fetch::code_linear_addr;
use hv_hwspec::linear::{self, LinearResult};
use hv_hwspec::paging::{self, WalkResult};
use vstd::prelude::*;

use super::*;
use crate::memory::spec::byte_at;
use crate::translate::spec::{linear_reads, model_access};

verus! {

impl View for CodeSegment {
    type V = hv_hwspec::fetch::CodeSegment;

    open spec fn view(&self) -> hv_hwspec::fetch::CodeSegment {
        hv_hwspec::fetch::CodeSegment {
            base: self.base,
            limit: self.limit,
            long: self.long,
            default_big: self.default_big,
        }
    }
}

/// The linear address of byte `i` of the instruction at `rip` in `cs`, if its offset in the code
/// segment doesn't wrap around and segmentation lets the processor fetch it.
pub open spec fn byte_linear_addr(
    regs: linear::LinearRegs,
    cs: hv_hwspec::fetch::CodeSegment,
    rip: u64,
    i: int,
) -> Option<u64> {
    if rip + i > u64::MAX {
        None
    } else {
        code_linear_addr(regs.efer, cs, (rip + i) as u64)
    }
}

/// An instruction fetch at CPL 3 if `cpl3`, and at CPL 0 to 2 otherwise.
pub open spec fn fetch_access(cpl3: bool) -> paging::Access {
    paging::Access { kind: AccessKind::Execute, cpl3, implicit: false, ac: false }
}

/// Byte `i` of the instruction at `rip` in `cs`, if hv can fetch it: segmentation gives its
/// linear address, translation permits an instruction fetch at the CPL, and the byte is readable.
pub open spec fn fetched<M: GpaReader>(
    mem: &M,
    features: linear::Features,
    regs: linear::LinearRegs,
    cs: hv_hwspec::fetch::CodeSegment,
    rip: u64,
    cpl3: bool,
    i: int,
) -> Option<u8> {
    match byte_linear_addr(regs, cs, rip, i) {
        None => None,
        Some(la) => match model_access(mem.mem(), features, regs, la, fetch_access(cpl3)) {
            Ok(gpa) => if mem.readable(gpa & !7u64) {
                Some(byte_at(mem.mem(), gpa))
            } else {
                None
            },
            Err(_) => None,
        },
    }
}

/// Whether translating the linear address of byte `i` reads a paging-structure entry that `mem`
/// can't read, which a hardware walk would turn into an EPT violation.
pub open spec fn walk_blocked<M: GpaReader>(
    mem: &M,
    features: linear::Features,
    regs: linear::LinearRegs,
    cs: hv_hwspec::fetch::CodeSegment,
    rip: u64,
    i: int,
) -> bool {
    &&& byte_linear_addr(regs, cs, rip, i) matches Some(la)
    &&& exists|gpa: u64| #[trigger]
        linear_reads(mem.mem(), features, regs, la, gpa) && !mem.readable(gpa)
}

/// Whether `t` is the model's translation of every address in the 4-KByte page `page`.
pub open spec fn cached(
    mem: PhysMem,
    features: linear::Features,
    regs: linear::LinearRegs,
    page: u64,
    t: Translation,
) -> bool {
    &&& t.pkey < 16
    &&& forall|la: u64|
        la >> 12 == page ==> #[trigger] linear::translate(mem, features, regs, la)
            == LinearResult::Paged(WalkResult::Translated(t@))
}

} // verus!
