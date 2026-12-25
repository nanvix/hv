// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which bytes the fetch returns: hv-guest's, for the registers and the code segment that the
//! block's view holds, over the memory that the fetch's memo read at the block's nested root; and
//! which nested types a port that reads through hv's write-back direct map reads.

use hv_guest::fetch::Fetched;
use hv_guest::fetch::MAX_INSTRUCTION_LEN;
use hv_guest::fetch::spec::{fetched, walk_blocked};
use hv_guest::memo::Memo;
use hv_guest::memory::GpaReader;
use hv_hwspec::bits::bit;
use hv_hwspec::linear::{Features, LinearRegs};
use hv_paging::nested::MemType;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;

use super::Port;
use crate::block::entry::spec::view_cpl;

verus! {

/// A port that reads through hv's write-back direct map reads a page whose nested leaf has type
/// `memtype`: any type but write-combining.
pub open spec fn readable_type(memtype: Option<MemType>) -> bool {
    match memtype {
        Some(MemType::WriteCombining) | None => false,
        Some(_) => true,
    }
}

/// The 8-byte word at `gpa` as `mem` reads it, or 0, which isn't a present PDPTE, if it can't.
pub open spec fn entry<M: GpaReader>(mem: &M, gpa: u64) -> u64 {
    if mem.readable(gpa) {
        mem.mem()(gpa)
    } else {
        0
    }
}

/// The guest-physical address of PDPTE `j` of the PDPT at CR3[31:5].
pub open spec fn pdpte_addr(cr3: u64, j: int) -> u64 {
    (cr3 & 0xffff_ffe0) | ((j as u64) << 3)
}

/// The four PDPTEs of the PDPT at CR3[31:5], as `mem` reads them: under nested paging, the
/// processor reads them from memory as part of each walk (APM Vol. 2 §15.25.11).
pub open spec fn pdptes<M: GpaReader>(mem: &M, cr3: u64) -> Seq<u64> {
    Seq::new(4, |j: int| entry(mem, pdpte_addr(cr3, j)))
}

/// The guest in view `g` uses PAE paging, as hv-hwspec's `linear::paging_kind` decides it: CR0.PG
/// (bit 31) and CR4.PAE (bit 5) are set, and IA32_EFER.LME (bit 8) is clear.
pub open spec fn pae(g: Guest) -> bool {
    bit(g.reg(Reg::Cr0), 31) && bit(g.reg(Reg::Cr4), 5) && !bit(g.reg(Reg::Efer), 8)
}

/// The registers through which the guest in view `g` translates an instruction fetch: its CR0,
/// CR3, CR4, and EFER, the PDPTEs at CR3 as `mem` reads them while it uses PAE paging, and zeros
/// for the others, which an instruction fetch doesn't read.
pub open spec fn regs<M: GpaReader>(mem: &M, g: Guest) -> LinearRegs {
    LinearRegs {
        cr0: g.reg(Reg::Cr0),
        cr3: g.reg(Reg::Cr3),
        cr4: g.reg(Reg::Cr4),
        efer: g.reg(Reg::Efer),
        pdptes: if pae(g) {
            pdptes(mem, g.reg(Reg::Cr3))
        } else {
            Seq::new(4, |j: int| 0u64)
        },
        pkru: 0,
        pkrs: 0,
    }
}

/// The code segment of the guest in view `g`: CS's base and limit, and its L and D/B bits, bits
/// 13 and 14 of hv-virt's attributes.
pub open spec fn code_segment(g: Guest) -> hv_hwspec::fetch::CodeSegment {
    let attributes = g.reg(Reg::Attributes(Segment::Cs));
    hv_hwspec::fetch::CodeSegment {
        base: g.reg(Reg::Base(Segment::Cs)),
        limit: g.reg(Reg::Limit(Segment::Cs)) as u32,
        long: bit(attributes, 13),
        default_big: bit(attributes, 14),
    }
}

/// The guest in view `g` runs at CPL 3 (`view_cpl`, SS's DPL).
pub open spec fn cpl3(g: Guest) -> bool {
    view_cpl(g.state()) == 3
}

/// Byte `i` of the instruction at the CS:RIP of the guest in view `g`, if hv-guest fetches it on a
/// processor with `features`, over `mem`.
pub open spec fn byte<M: GpaReader>(mem: &M, features: Features, g: Guest, i: int) -> Option<u8> {
    fetched(mem, features, regs(mem, g), code_segment(g), g.reg(Reg::Rip), cpl3(g), i)
}

/// Translating the linear address of byte `i` reads a paging-structure entry that `mem` can't
/// read, which a hardware walk would turn into a nested page fault.
pub open spec fn blocked<M: GpaReader>(mem: &M, features: Features, g: Guest, i: int) -> bool {
    walk_blocked(mem, features, regs(mem, g), code_segment(g), g.reg(Reg::Rip), i)
}

/// `r` holds the bytes of the instruction at the CS:RIP of the guest in view `g` that hv-guest
/// fetches on a processor with `features`, over `mem`: each that it fetches, up to the first that
/// it can't, and zeros after them.
pub open spec fn instruction<M: GpaReader>(
    mem: &M,
    features: Features,
    g: Guest,
    r: Fetched,
) -> bool {
    &&& forall|i: int| 0 <= i < r.len ==> #[trigger] byte(mem, features, g, i) == Some(r.bytes@[i])
    &&& forall|i: int| r.len <= i < MAX_INSTRUCTION_LEN ==> r.bytes@[i] == 0
    &&& r.len < MAX_INSTRUCTION_LEN ==> byte(mem, features, g, r.len as int) is None || blocked(
        mem,
        features,
        g,
        r.len as int,
    )
}

/// hv fetched `bytes` at the CS:RIP of the guest in view `g` on processor `cpu`, once that had made
/// `runs` runs of guests, and before the next one: what the guest's own fetch would take there
/// (`instruction`), with the processor's paging features `features`, of one memory, each of whose
/// words a port of type `P` returned then (`Port::word`). That says nothing of the word at which the
/// bytes stop, which the port refused.
#[verifier::opaque]
pub open spec fn fetched_at<P: Port>(
    features: Features,
    cpu: nat,
    runs: nat,
    g: Guest,
    bytes: Seq<u8>,
) -> bool {
    exists|memo: Memo, r: Fetched|
        {
            &&& #[trigger] instruction(&memo, features, g, r)
            &&& r.len <= MAX_INSTRUCTION_LEN
            &&& forall|gpa: u64| #[trigger]
                memo.entry(gpa) matches Some(Some(v)) ==> P::word(g.nested_root, gpa, cpu, runs, v)
            &&& bytes == r.bytes@.subrange(0, r.len as int)
        }
}

/// Which bytes hv fetches at its guests' CS:RIP: after how many runs of guests on the processor, of
/// the guest in which view, and the bytes.
pub type Fetches = spec_fn(nat, Guest, Seq<u8>) -> bool;

/// hv's fetches through ports of type `P`, on processor `cpu`, with paging features `features`
/// (`fetched_at`).
pub open spec fn fetches<P: Port>(features: Features, cpu: nat) -> Fetches {
    |runs: nat, g: Guest, bytes: Seq<u8>| fetched_at::<P>(features, cpu, runs, g, bytes)
}

} // verus!
