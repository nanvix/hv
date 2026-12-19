// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which bytes the fetch returns: hv-guest's, for the registers and the code segment that the
//! block's view holds, over the partition's memory at its nested root; and which nested types a
//! port that reads through hv's write-back direct map reads.

use hv_guest::fetch::spec::{fetched, walk_blocked};
use hv_guest::memory::GpaReader;
use hv_hwspec::bits::bit;
use hv_hwspec::linear::{Features, LinearRegs};
use hv_paging::nested::MemType;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;

use super::{Partition, Port};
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

/// The reader of the guest-physical memory of the guest in view `g`: `port` at its nested root.
pub open spec fn reader<'a, P: Port>(port: &'a P, g: Guest) -> Partition<'a, P> {
    Partition { port, root: g.nested_root }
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
/// processor with `features`, over `port` at the guest's nested root.
pub open spec fn byte<P: Port>(port: &P, features: Features, g: Guest, i: int) -> Option<u8> {
    let mem = reader(port, g);
    fetched(&mem, features, regs(&mem, g), code_segment(g), g.reg(Reg::Rip), cpl3(g), i)
}

/// Translating the linear address of byte `i` reads a paging-structure entry that `port` can't
/// read, which a hardware walk would turn into a nested page fault.
pub open spec fn blocked<P: Port>(port: &P, features: Features, g: Guest, i: int) -> bool {
    let mem = reader(port, g);
    walk_blocked(&mem, features, regs(&mem, g), code_segment(g), g.reg(Reg::Rip), i)
}

} // verus!
