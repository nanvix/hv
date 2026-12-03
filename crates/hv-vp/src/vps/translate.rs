// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TranslateGva's walk (docs/abi.md, "Translation and events"): a VP's guest page tables, walked
//! by hv-guest's verified walker as an access with the call's checks would in the VP's state,
//! through the child's address space. The walk uses the paging features of hv's CPUs, as a
//! hardware walk does whatever the child's CPUID reports. It reads each word of the child's memory
//! at most once (hv-guest's `Memo`), so it follows one memory whatever the child writes meanwhile.
//! hv-spec leaves the call's result open, so the result codes rest on the walker's own proofs.

use vstd::prelude::*;

use hv_abi_verus::event::{translate_flags, translate_result};
use hv_abi_verus::register::register_name as name;
use hv_guest::access::{Access, AccessKind, permitted};
use hv_guest::memo::{Memo, RawReader, walk};
use hv_guest::regs::{Features, Regs};
use hv_guest::translate::Mapping;
use hv_guest::translation::{Fault, Translation};
use hv_partition::guest::SpaceMemory;
use hv_partition::ports::{AddressSpace, HostRam};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};

use crate::record::Record;

use super::Blocks;

#[cfg(test)]
mod tests;

verus! {

/// CR0.PG.
const CR0_PG: u64 = 1 << 31;

/// CR4.PAE.
const CR4_PAE: u64 = 1 << 5;

/// CR4.SMEP and CR4.SMAP.
const CR4_SMEP_SMAP: u64 = 3 << 20;

/// IA32_EFER.LME.
const EFER_LME: u64 = 1 << 8;

/// RFLAGS.AC.
const RFLAGS_AC: u64 = 1 << 18;

/// A child's memory as the walk reads it, which also tells a guest frame that the child's address
/// space doesn't map from one that the child can't read.
pub trait ChildMemory: RawReader {
    /// Whether the child's address space maps the guest frame that holds `gpa`.
    fn mapped(&self, gpa: u64) -> bool;
}

impl<'a, A: AddressSpace, R: HostRam> ChildMemory for SpaceMemory<'a, A, R> {
    fn mapped(&self, gpa: u64) -> bool {
        SpaceMemory::mapped(self, gpa)
    }
}

/// The paging features of hv's CPUs, which every walk uses.
pub struct Paging {
    features: Features,
}

impl Paging {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.features.wf()
    }

    /// The paging features of this CPU, which hv's CPUs share: MAXPHYADDR (CPUID.80000008H:EAX
    /// bits 7:0), 1-GByte pages (CPUID.80000001H:EDX bit 26), and PSE-36 (CPUID.01H:EDX bit 17).
    pub fn new<B: ControlBlock, M: Blocks<B>>() -> (p: Paging) {
        let width = (M::cpuid(0x8000_0008, 0)[0] & 0xff) as u8;
        Paging {
            features: Features {
                maxphyaddr: if width > 52 {
                    52
                } else {
                    width
                },
                page_1g: M::cpuid(0x8000_0001, 0)[3] & (1 << 26) != 0,
                pse36: M::cpuid(1, 0)[3] & (1 << 17) != 0,
            },
        }
    }

    /// The features, which hv-guest's walker takes.
    pub fn features(&self) -> (f: &Features)
        ensures
            f.wf(),
    {
        proof {
            use_type_invariant(self);
        }
        &self.features
    }
}

/// A VP's registers that a walk of its page tables depends on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VpRegs {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    /// IA32_EFER.
    pub efer: u64,
    /// SS's attributes, in the layout of VMX's access rights, whose DPL is the CPL (SDM Vol. 3C
    /// §25.3.1.5).
    pub ss: u64,
    pub rflags: u64,
    pub pkru: u32,
}

impl VpRegs {
    /// The registers of the VP whose record is `rec` and whose PKRU is `pkru`, with the register
    /// page's dirty fields `dirty` in place of the VP's own: SS, whose TLFS value holds its
    /// attributes in bits 127:112, and RFLAGS.
    pub fn of<B: ControlBlock>(rec: &Record<B>, pkru: u32, dirty: &[(u32, u128)]) -> VpRegs {
        let ss = match dirty_value(dirty, name::SS.0) {
            Some(segment) => (segment >> 112) as u64,
            None => rec.block.reg(Reg::Attributes(Segment::Ss)),
        };
        let rflags = match dirty_value(dirty, name::RFLAGS.0) {
            Some(value) => value as u64,
            None => rec.block.reg(Reg::Rflags),
        };
        VpRegs {
            cr0: rec.block.reg(Reg::Cr0),
            cr3: rec.block.reg(Reg::Cr3),
            cr4: rec.block.reg(Reg::Cr4),
            efer: rec.block.reg(Reg::Efer),
            ss,
            rflags,
            pkru,
        }
    }
}

/// TranslateGva's result for guest-virtual page `gva_page` of a VP with registers `vp`, on CPUs
/// with `features`, through the child's memory `mem`, as an access with the checks `flags` would:
/// its result code and, if it succeeds, the guest-physical page. With PRIVILEGE_EXEMPT, the checks
/// ignore the access mode: the access is a supervisor one, with SMEP and SMAP off. A page above
/// the 52 bits of a linear address isn't present.
pub fn translate_gva<G: ChildMemory>(
    features: &Features,
    mem: &G,
    vp: &VpRegs,
    gva_page: u64,
    flags: u64,
) -> (u32, u64)
    requires
        features.wf(),
{
    if gva_page >= 1u64 << 52 {
        return (translate_result::PAGE_NOT_PRESENT.0, 0);
    }
    let la = gva_page << 12;
    let mut memo = Memo::new();
    let pdptes = if vp.cr0 & CR0_PG != 0 && vp.cr4 & CR4_PAE != 0 && vp.efer & EFER_LME == 0 {
        match load_pdptes(mem, &mut memo, vp.cr3) {
            Ok(entries) => entries,
            Err(gpa) => return (unreadable(mem, gpa), 0),
        }
    } else {
        [0u64;4]
    };
    let regs = Regs {
        cr0: vp.cr0,
        cr3: vp.cr3,
        cr4: vp.cr4,
        efer: vp.efer,
        pdptes,
        pkru: vp.pkru,
        pkrs: 0,
    };
    let t = match walk(mem, &mut memo, features, &regs, la) {
        Ok(Mapping::Unpaged(gpa)) => return (translate_result::SUCCESS.0, gpa >> 12),
        Ok(Mapping::Paged(t)) => t,
        Err(fault) => return (failure(mem, fault), 0),
    };
    let exempt = flags & translate_flags::PRIVILEGE_EXEMPT.0 != 0;
    let checked = if exempt {
        Regs { cr4: vp.cr4 & !CR4_SMEP_SMAP, ..regs }
    } else {
        regs
    };
    let cpl3 = !exempt && (vp.ss >> 5) & 3 == 3;
    let ac = vp.rflags & RFLAGS_AC != 0;
    if !permits(features, &checked, &t, flags, cpl3, ac) {
        return (translate_result::PRIVILEGE_VIOLATION.0, 0);
    }
    let shift = t.size.shift();
    proof {
        assert(1u64 << shift >= 1) by (bit_vector)
            requires
                shift <= 30,
        ;
    }
    let offset = la & ((1u64 << shift) - 1);
    (translate_result::SUCCESS.0, (t.page | offset) >> 12)
}

/// Whether translation `t`, from a walk with `regs`, permits each access that `flags` validates:
/// a read, a write, and an instruction fetch, at CPL 3 if `cpl3`, with RFLAGS.AC = `ac`.
fn permits(
    features: &Features,
    regs: &Regs,
    t: &Translation,
    flags: u64,
    cpl3: bool,
    ac: bool,
) -> bool
    requires
        features.wf(),
        t.pkey < 16,
{
    let read = Access { kind: AccessKind::Read, cpl3, implicit: false, ac };
    let write = Access { kind: AccessKind::Write, cpl3, implicit: false, ac };
    let execute = Access { kind: AccessKind::Execute, cpl3, implicit: false, ac };
    (flags & translate_flags::VALIDATE_READ.0 == 0 || permitted(features, regs, t, &read)) && (flags
        & translate_flags::VALIDATE_WRITE.0 == 0 || permitted(features, regs, t, &write)) && (flags
        & translate_flags::VALIDATE_EXECUTE.0 == 0 || permitted(features, regs, t, &execute))
}

/// The result code of a walk that faulted with `fault`. hv-abi has no code for a non-canonical
/// address, which 4-level and 5-level paging don't translate, so it reads as a page that isn't
/// present.
fn failure<G: ChildMemory>(mem: &G, fault: Fault) -> u32 {
    match fault {
        Fault::NotPresent | Fault::NonCanonical => translate_result::PAGE_NOT_PRESENT.0,
        Fault::ReservedBit => translate_result::INVALID_PAGE_TABLE_FLAGS.0,
        Fault::Denied => translate_result::PRIVILEGE_VIOLATION.0,
        Fault::Unreadable(gpa) => unreadable(mem, gpa),
    }
}

/// The result code of a walk that couldn't read the paging-structure entry at `gpa`: the child's
/// address space doesn't map its guest frame, or doesn't let the child read it.
fn unreadable<G: ChildMemory>(mem: &G, gpa: u64) -> u32 {
    if mem.mapped(gpa) {
        translate_result::GPA_NO_READ_ACCESS.0
    } else {
        translate_result::GPA_UNMAPPED.0
    }
}

/// The PDPTEs that PAE paging translates through, as MOV to CR3 loads them (SDM Vol. 3A §5.4.1):
/// the 4 entries of the page-directory-pointer table at CR3 bits 31:5, read through `memo`, or the
/// address of one that can't be read. A VP's record doesn't keep the PDPTE registers, so the walk
/// reads them again.
fn load_pdptes<R: RawReader>(raw: &R, memo: &mut Memo, cr3: u64) -> (r: Result<[u64; 4], u64>)
    requires
        old(memo).wf(),
        old(memo).agrees(raw),
    ensures
        final(memo).wf(),
        final(memo).agrees(raw),
{
    let base = cr3 & 0xffff_ffe0;
    let mut entries = [0u64;4];
    let mut k: u64 = 0;
    while k < 4
        invariant
            k <= 4,
            base == cr3 & 0xffff_ffe0,
            memo.wf(),
            memo.agrees(raw),
        decreases 4 - k,
    {
        proof {
            assert(((cr3 & 0xffff_ffe0) | (k << 3)) & 7 == 0) by (bit_vector);
        }
        let gpa = base | (k << 3);
        match memo.load(raw, gpa) {
            Some(entry) => {
                entries[k as usize] = entry;
            },
            None => return Err(gpa),
        }
        k += 1;
    }
    Ok(entries)
}

/// Register `n`'s value among the register page's dirty fields `dirty`, if the VMM changed it
/// there.
fn dirty_value(dirty: &[(u32, u128)], n: u32) -> (r: Option<u128>)
    ensures
        r matches Some(v) ==> exists|k: int| 0 <= k < dirty@.len() && dirty@[k] == (n, v),
        r is None ==> forall|k: int| 0 <= k < dirty@.len() ==> #[trigger] dirty@[k].0 != n,
{
    let mut k: usize = 0;
    while k < dirty.len()
        invariant
            k <= dirty@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] dirty@[j].0 != n,
        decreases dirty@.len() - k,
    {
        if dirty[k].0 == n {
            return Some(dirty[k].1);
        }
        k += 1;
    }
    None
}

} // verus!
