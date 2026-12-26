// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which bytes the fetch returns: hv-guest's, for the registers and the code segment that the
//! block's view holds, over the memory that the fetch's memo read, as hv-svm's `fetch::spec` has
//! them.

use hv_guest::fetch::spec::{fetched, walk_blocked};
use hv_guest::fetch::{Fetched, MAX_INSTRUCTION_LEN};
use hv_guest::memo::Memo;
use hv_guest::memory::GpaReader;
use hv_hwspec::bits::bit;
use hv_hwspec::linear::{Features, LinearRegs};
use hv_spec::prim::CpuId;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;

use crate::dispatch::spec_pae_paging;

verus! {

/// The guest in view `g` is in 32-bit PAE paging mode as the processor has it, by IA32_EFER.LMA
/// (`dispatch::spec_pae_paging`), or as hv-hwspec's `linear::paging_kind` selects it, by
/// IA32_EFER.LME (bit 8): CR0.PG (bit 31) and CR4.PAE (bit 5) are set, and that bit is clear.
pub open spec fn pae_mode(g: Guest) -> bool {
    spec_pae_paging(g) || (g.reg(Reg::Cr0) & 0x8000_0000 != 0 && g.reg(Reg::Cr4) & 0x20 != 0
        && g.reg(Reg::Efer) & 0x100 == 0)
}

/// The registers through which the guest in view `g` translates an instruction fetch outside
/// 32-bit PAE paging: its CR0, CR3, CR4, and EFER, and zeros for the others, which such a fetch
/// doesn't read.
pub open spec fn regs(g: Guest) -> LinearRegs {
    LinearRegs {
        cr0: g.reg(Reg::Cr0),
        cr3: g.reg(Reg::Cr3),
        cr4: g.reg(Reg::Cr4),
        efer: g.reg(Reg::Efer),
        pdptes: Seq::new(4, |j: int| 0u64),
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

/// The guest in view `g` runs at CPL 3: SS's DPL, bits 6:5 of its attributes.
pub open spec fn cpl3(g: Guest) -> bool {
    (g.reg(Reg::Attributes(Segment::Ss)) >> 5) & 3 == 3
}

/// Byte `i` of the instruction at the CS:RIP of the guest in view `g`, if hv-guest fetches it on a
/// processor with `features`, over `mem`.
pub open spec fn byte<M: GpaReader>(mem: &M, features: Features, g: Guest, i: int) -> Option<u8> {
    fetched(mem, features, regs(g), code_segment(g), g.reg(Reg::Rip), cpl3(g), i)
}

/// Translating the linear address of byte `i` reads a paging-structure entry that `mem` can't
/// read: a refusal of the software walk's reader, from which nothing follows about what the
/// processor's own walk would do.
pub open spec fn blocked<M: GpaReader>(mem: &M, features: Features, g: Guest, i: int) -> bool {
    walk_blocked(mem, features, regs(g), code_segment(g), g.reg(Reg::Rip), i)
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

/// A read of the partition's memory on CPU `cpu`, which had made `runs` runs of guests by then
/// (`Processor::runs`), may have returned `value` for the word at `gpa`: only a name for what the
/// host's reads for a fetch returned (`super::Port::read_on`), which hv-guest's `RawReader::word`
/// gives each word that the fetch's memo holds. By it, `fetched_at` says which bytes hv fetched,
/// and when.
pub uninterp spec fn word(gpa: u64, cpu: CpuId, runs: nat, value: u64) -> bool;

/// hv fetched `bytes` at the CS:RIP of the guest in view `g` on CPU `cpu`, once that had made `runs`
/// runs of guests, and before the next one: what the guest's own fetch would take there
/// (`instruction`), with the paging features `features`, of one memory, each of whose words a read
/// returned then (`word`). That says nothing of the word at which the bytes stop, which the host
/// refused. It's hv-svm's `fetch::spec::fetched_at`, with no nested root, which the host's reads
/// don't take.
#[verifier::opaque]
pub open spec fn fetched_at(
    features: Features,
    cpu: CpuId,
    runs: nat,
    g: Guest,
    bytes: Seq<u8>,
) -> bool {
    exists|memo: Memo, r: Fetched|
        {
            &&& #[trigger] instruction(&memo, features, g, r)
            &&& r.len <= MAX_INSTRUCTION_LEN
            &&& forall|gpa: u64| #[trigger]
                memo.entry(gpa) matches Some(Some(v)) ==> word(gpa, cpu, runs, v)
            &&& bytes == r.bytes@.subrange(0, r.len as int)
        }
}

} // verus!
