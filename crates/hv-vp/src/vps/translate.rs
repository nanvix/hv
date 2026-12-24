// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TranslateGva's walk (docs/abi.md, "Translation and events"): a VP's guest page tables, walked
//! by hv-guest's verified walker as an access with the call's checks would in the VP's state,
//! through the child's address space. The walk uses the paging features of hv's CPUs, as a
//! hardware walk does whatever the child's CPUID reports. It reads each word of the child's memory
//! at most once (hv-guest's `Memo`), so it follows one memory whatever the child writes meanwhile,
//! and its result is hv-spec's `translate::walk` through the words that it read.

use vstd::prelude::*;

use hv_abi_verus::event::{translate_flags, translate_result};
use hv_abi_verus::register::register_name as name;
use hv_guest::access::{Access, AccessKind, permitted};
use hv_guest::memo::{Memo, RawReader, walk};
use hv_guest::pae::pdpte_reserved_bit_set;
use hv_guest::regs::{Controls, Features, Regs};
use hv_guest::translate::Mapping;
use hv_guest::translation::{Fault, Translation};
use hv_partition::guest::SpaceMemory;
use hv_partition::ports::{AddressSpace, HostRam};
use hv_virt::block::ControlBlock;

#[cfg(verus_only)]
use hv_guest::memo::proofs::lemma_read_by;
#[cfg(verus_only)]
use hv_guest::memo::read_by;
#[cfg(verus_only)]
use hv_hwspec::pae::PaeMode;
#[cfg(verus_only)]
use hv_partition::partition::vp::spec::regs_of;
#[cfg(verus_only)]
use hv_spec::hypercall::translate;
#[cfg(verus_only)]
use hv_spec::prim::{Gfn, Mapping as GuestMapping};

use crate::directory::Records;
use crate::record::Record;

use super::{Blocks, regs};

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
pub(crate) mod tests;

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
    /// The child's address space.
    spec fn aspace(&self) -> Map<Gfn, GuestMapping>;

    /// The walk can read a word exactly where the child's address space lets the child read it,
    /// which holds still while the walk reads.
    proof fn lemma_readable(&self, gpa: u64)
        ensures
            self.readable(gpa) == translate::readable(self.aspace(), gpa as nat),
            self.stable(),
    ;

    /// Whether the child's address space maps the guest frame that holds `gpa`.
    fn mapped(&self, gpa: u64) -> (mapped: bool)
        ensures
            mapped == self.aspace().contains_key(gpa as nat / 4096),
    ;
}

impl<'a, A: AddressSpace, R: HostRam> ChildMemory for SpaceMemory<'a, A, R> {
    open spec fn aspace(&self) -> Map<Gfn, GuestMapping> {
        self.space().view()
    }

    proof fn lemma_readable(&self, gpa: u64) {
    }

    fn mapped(&self, gpa: u64) -> (mapped: bool) {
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
        &&& self.features.wf()
        &&& self.features@ == translate::features()
    }

    /// The paging features of this CPU, which hv's CPUs share: MAXPHYADDR (CPUID.80000008H:EAX
    /// bits 7:0), 1-GByte pages (CPUID.80000001H:EDX bit 26), PSE-36 (CPUID.01H:EDX bit 17), and
    /// AMD's paging where CPUID.0's vendor is AMD's or Hygon's.
    pub fn new<B: ControlBlock, M: Blocks<B>>() -> (p: Paging) {
        let vendor = M::cpuid(0, 0);
        let widths = M::cpuid(0x8000_0008, 0);
        let extended = M::cpuid(0x8000_0001, 0);
        let basic = M::cpuid(1, 0);
        let width = (widths[0] & 0xff) as u8;
        let features = Features {
            maxphyaddr: if width > 52 {
                52
            } else {
                width
            },
            page_1g: extended[3] & 0x0400_0000 != 0,
            pse36: basic[3] & 0x0002_0000 != 0,
            amd: amd_vendor(vendor[1], vendor[3], vendor[2]),
        };
        proof {
            proofs::lemma_features(vendor, widths[0], extended[3], basic[3], features);
        }
        Paging { features }
    }

    /// The features, which hv-guest's walker takes: hv-spec's `translate::features`.
    pub fn features(&self) -> (f: &Features)
        ensures
            f.wf(),
            f@ == translate::features(),
    {
        proof {
            use_type_invariant(self);
        }
        &self.features
    }
}

/// Whether CPUID.0's vendor, in EBX, EDX, and ECX, is "AuthenticAMD" or "HygonGenuine" (hv-spec's
/// `translate::amd_vendor`).
fn amd_vendor(ebx: u32, edx: u32, ecx: u32) -> (amd: bool)
    ensures
        amd == translate::amd_vendor(ebx as nat, edx as nat, ecx as nat),
{
    (ebx == 0x6874_7541 && edx == 0x6974_6e65 && ecx == 0x444d_4163) || (ebx == 0x6f67_7948 && edx
        == 0x6e65_476e && ecx == 0x656e_6975)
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
    /// page's dirty fields `dirty` in place of the VP's own, as the VP reads them: CR0 and CR4 with
    /// the bits that hv owns from their shadows, and SS's attributes from bits 127:112 of its TLFS
    /// value.
    pub fn of<B: ControlBlock, M: Records<Record<B>>>(
        rec: &Record<B>,
        pkru: u32,
        dirty: &[(u32, u128)],
    ) -> (vp: VpRegs)
        requires
            rec.areas::<M>(),
        ensures
            vp == spec::vp_regs(*rec, pkru, dirty@),
    {
        VpRegs {
            cr0: field::<B, M>(rec, dirty, name::CR0.0) as u64,
            cr3: field::<B, M>(rec, dirty, name::CR3.0) as u64,
            cr4: field::<B, M>(rec, dirty, name::CR4.0) as u64,
            efer: field::<B, M>(rec, dirty, name::EFER.0) as u64,
            ss: (field::<B, M>(rec, dirty, name::SS.0) >> 112) as u64,
            rflags: field::<B, M>(rec, dirty, name::RFLAGS.0) as u64,
            pkru,
        }
    }
}

/// Register `n` of the VP whose record is `rec`, in the TLFS format, with the register page's dirty
/// fields `dirty` in place of the VP's own.
fn field<B: ControlBlock, M: Records<Record<B>>>(
    rec: &Record<B>,
    dirty: &[(u32, u128)],
    n: u32,
) -> (v: u128)
    requires
        rec.areas::<M>(),
    ensures
        v as int == spec::field(*rec, dirty@, n as nat),
{
    match dirty_value(dirty, n) {
        Some(v) => v,
        None => regs::read::<B, M>(rec, n),
    }
}

/// TranslateGva's result for guest-virtual page `gva_page` of a VP with registers `vp`, on CPUs
/// with `features`, through the child's memory `mem`, as an access with the checks `flags` would:
/// its result code and, if it succeeds, the guest-physical page. That's hv-spec's
/// `translate::walk` through the words that the walk read, each a value that a read through `mem`
/// returned at it (`read_by`): with PRIVILEGE_EXEMPT, the checks ignore the access mode, and a
/// page above the 52 bits of a linear address isn't present.
pub fn translate_gva<G: ChildMemory>(
    features: &Features,
    mem: &G,
    vp: &VpRegs,
    gva_page: u64,
    flags: u64,
) -> (r: (u32, u64))
    requires
        features.wf(),
    ensures
        exists|memory: Map<nat, nat>| #[trigger]
            translate::walk(
                features@,
                mem.aspace(),
                vp.linear(),
                vp.ss,
                vp.rflags,
                gva_page as nat,
                flags as nat,
                memory,
            ) == (r.0 as nat, r.1 as nat) && read_by(mem, memory) && translate::read_all(
                features@,
                mem.aspace(),
                vp.linear(),
                gva_page as nat,
                memory,
            ),
{
    if gva_page >= 0x10_0000_0000_0000 {
        proof {
            proofs::lemma_beyond(features@, mem, *vp, gva_page, flags);
            assert(read_by(mem, Map::<nat, nat>::empty()));
        }
        return (translate_result::PAGE_NOT_PRESENT.0, 0);
    }
    let la = gva_page * 4096;
    let pae = vp.cr0 & CR0_PG != 0 && vp.cr4 & CR4_PAE != 0 && vp.efer & EFER_LME == 0;
    let mut memo = Memo::new();
    proof {
        proofs::lemma_pae(*vp);
        mem.lemma_readable(0);
    }
    let pdptes = if pae {
        match load_pdptes(mem, &mut memo, vp.cr3) {
            Ok(entries) => entries,
            Err(gpa) => {
                proof {
                    proofs::lemma_pdpt_unreadable(features@, mem, *vp, gva_page, flags, gpa, memo);
                    lemma_read_by(memo, mem);
                }
                return (unreadable(mem, gpa), 0);
            },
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
    let c = Controls::new(features, &regs);
    proof {
        proofs::lemma_loaded(mem, *vp, memo, pdptes);
    }
    if pae && refused(&c, &pdptes) {
        proof {
            proofs::lemma_refused(features@, mem, *vp, gva_page, flags, memo, pdptes);
            lemma_read_by(memo, mem);
        }
        return (translate_result::INVALID_PAGE_TABLE_FLAGS.0, 0);
    }
    let ghost loaded = memo;
    let walked = walk(mem, &mut memo, features, &regs, la);
    proof {
        proofs::lemma_walked(
            features@,
            mem,
            *vp,
            gva_page,
            flags,
            loaded,
            memo,
            pdptes,
            regs@,
            walked,
        );
        lemma_read_by(memo, mem);
    }
    let t = match walked {
        Ok(Mapping::Unpaged(gpa)) => {
            proof {
                proofs::lemma_page(gpa);
            }
            return (translate_result::SUCCESS.0, gpa >> 12);
        },
        Ok(Mapping::Paged(t)) => t,
        Err(fault) => return (failure(mem, fault), 0),
    };
    if !permits(features, &regs, &t, flags, vp.ss, vp.rflags) {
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
    proof {
        proofs::lemma_offset(t@, la, shift);
        proofs::lemma_page(t.page | offset);
    }
    (translate_result::SUCCESS.0, (t.page | offset) >> 12)
}

/// Whether translation `t`, from a walk with `regs`, permits each access that `flags` validates:
/// a read, a write, and an instruction fetch, at CPL 3 if the DPL in SS's attributes `ss` is 3,
/// with RFLAGS.AC from `rflags`. With PRIVILEGE_EXEMPT, the accesses are supervisor ones, with SMEP
/// and SMAP off.
fn permits(
    features: &Features,
    regs: &Regs,
    t: &Translation,
    flags: u64,
    ss: u64,
    rflags: u64,
) -> (allowed: bool)
    requires
        features.wf(),
        t.pkey < 16,
    ensures
        allowed == translate::permits(features@, regs@, t@, flags as nat, ss, rflags),
{
    let exempt = flags & translate_flags::PRIVILEGE_EXEMPT.0 != 0;
    let checked = if exempt {
        Regs { cr4: regs.cr4 & !CR4_SMEP_SMAP, ..*regs }
    } else {
        *regs
    };
    let cpl3 = !exempt && (ss >> 5) & 3 == 3;
    let ac = rflags & RFLAGS_AC != 0;
    let read = Access { kind: AccessKind::Read, cpl3, implicit: false, ac };
    let write = Access { kind: AccessKind::Write, cpl3, implicit: false, ac };
    let execute = Access { kind: AccessKind::Execute, cpl3, implicit: false, ac };
    (flags & translate_flags::VALIDATE_READ.0 == 0 || permitted(features, &checked, t, &read)) && (
    flags & translate_flags::VALIDATE_WRITE.0 == 0 || permitted(features, &checked, t, &write)) && (
    flags & translate_flags::VALIDATE_EXECUTE.0 == 0 || permitted(features, &checked, t, &execute))
}

/// Whether MOV to CR3 refuses PDPTEs `pdptes` with controls `c`: a present one sets a reserved bit
/// (SDM Vol. 3A §5.4.1).
fn refused(c: &Controls, pdptes: &[u64; 4]) -> (r: bool)
    requires
        c.maxphyaddr <= 52,
    ensures
        r == translate::pdptes_refused(PaeMode { nxe: c.nxe, maxphyaddr: c.maxphyaddr }, pdptes@),
{
    let ghost mode = PaeMode { nxe: c.nxe, maxphyaddr: c.maxphyaddr };
    let mut k: usize = 0;
    while k < 4
        invariant
            k <= 4,
            c.maxphyaddr <= 52,
            mode == (PaeMode { nxe: c.nxe, maxphyaddr: c.maxphyaddr }),
            forall|j: int| 0 <= j < k ==> !#[trigger] translate::pdpte_refused(mode, pdptes@[j]),
        decreases 4 - k,
    {
        let e = pdptes[k];
        proof {
            proofs::lemma_present(e);
        }
        if e & 1 != 0 && pdpte_reserved_bit_set(c, e) {
            assert(translate::pdpte_refused(mode, pdptes@[k as int]));
            return true;
        }
        k += 1;
    }
    false
}

/// The result code of a walk that faulted with `fault`. hv-abi has no code for a non-canonical
/// address, which 4-level and 5-level paging don't translate, so it reads as a page that isn't
/// present.
fn failure<G: ChildMemory>(mem: &G, fault: Fault) -> (code: u32)
    ensures
        code as nat == match fault {
            Fault::NotPresent | Fault::NonCanonical => translate_result::PAGE_NOT_PRESENT.0 as nat,
            Fault::ReservedBit => translate_result::INVALID_PAGE_TABLE_FLAGS.0 as nat,
            Fault::Denied => translate_result::PRIVILEGE_VIOLATION.0 as nat,
            Fault::Unreadable(gpa) => translate::unreadable(mem.aspace(), gpa as nat),
        },
{
    match fault {
        Fault::NotPresent | Fault::NonCanonical => translate_result::PAGE_NOT_PRESENT.0,
        Fault::ReservedBit => translate_result::INVALID_PAGE_TABLE_FLAGS.0,
        Fault::Denied => translate_result::PRIVILEGE_VIOLATION.0,
        Fault::Unreadable(gpa) => unreadable(mem, gpa),
    }
}

/// The result code of a walk that couldn't read the paging-structure entry at `gpa`: the child's
/// address space doesn't map its guest frame, or doesn't let the child read it.
fn unreadable<G: ChildMemory>(mem: &G, gpa: u64) -> (code: u32)
    ensures
        code as nat == translate::unreadable(mem.aspace(), gpa as nat),
{
    if mem.mapped(gpa) {
        translate_result::GPA_NO_READ_ACCESS.0
    } else {
        translate_result::GPA_UNMAPPED.0
    }
}

/// The PDPTEs that PAE paging translates through, as MOV to CR3 loads them (SDM Vol. 3A §5.4.1):
/// the 4 entries of the page-directory-pointer table at CR3 bits 31:5, read through a new memo,
/// or the address of one that can't be read. A VP's record doesn't keep the PDPTE registers, so
/// the walk reads them again.
fn load_pdptes<R: RawReader>(raw: &R, memo: &mut Memo, cr3: u64) -> (r: Result<[u64; 4], u64>)
    requires
        raw.stable(),
        old(memo).wf(),
        old(memo).agrees(raw),
        old(memo).spec_len() == 0,
        forall|g: u64| #[trigger] old(memo).entry(g) is None,
    ensures
        final(memo).wf(),
        final(memo).agrees(raw),
        final(memo).spec_len() <= 4,
        match r {
            Ok(entries) => forall|k: u64|
                k < 4 ==> #[trigger] final(memo).read_spec(translate::pdpte_addr(cr3, k)) == Some(
                    entries@[k as int],
                ),
            Err(gpa) => {
                &&& exists|k: u64| k < 4 && gpa == #[trigger] translate::pdpte_addr(cr3, k)
                &&& !raw.readable(gpa)
            },
        },
{
    let base = cr3 & 0xffff_ffe0;
    let mut entries = [0u64;4];
    let mut k: u64 = 0;
    while k < 4
        invariant
            k <= 4,
            raw.stable(),
            base == cr3 & 0xffff_ffe0,
            memo.wf(),
            memo.agrees(raw),
            memo.spec_len() <= k,
            forall|j: u64|
                j < k ==> #[trigger] memo.read_spec(translate::pdpte_addr(cr3, j)) == Some(
                    entries@[j as int],
                ),
            forall|j: u64|
                k <= j < 4 ==> #[trigger] memo.entry(translate::pdpte_addr(cr3, j)) is None,
        decreases 4 - k,
    {
        proof {
            assert(((cr3 & 0xffff_ffe0) | (k << 3)) & 7 == 0) by (bit_vector);
            proofs::lemma_pdpte_addrs(cr3, k);
        }
        let gpa = base | (k << 3);
        let ghost before = *memo;
        let value = memo.load(raw, gpa);
        proof {
            assert(gpa == translate::pdpte_addr(cr3, k));
            assert forall|j: u64| j < 4 && j != k implies #[trigger] memo.entry(
                translate::pdpte_addr(cr3, j),
            ) == before.entry(translate::pdpte_addr(cr3, j)) by {}
            assert forall|j: u64| j < 4 && j != k implies #[trigger] memo.read_spec(
                translate::pdpte_addr(cr3, j),
            ) == before.read_spec(translate::pdpte_addr(cr3, j)) by {
                assert(memo.entry(translate::pdpte_addr(cr3, j)) == before.entry(
                    translate::pdpte_addr(cr3, j),
                ));
            }
        }
        match value {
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
/// there: the last pair for `n`, as hv-partition's `regs_of` takes a list of pairs.
fn dirty_value(dirty: &[(u32, u128)], n: u32) -> (r: Option<u128>)
    ensures
        r is Some == regs_of(dirty@).contains_key(n as nat),
        r matches Some(v) ==> v as int == regs_of(dirty@)[n as nat],
{
    let mut r: Option<u128> = None;
    let mut k: usize = 0;
    while k < dirty.len()
        invariant
            k <= dirty@.len(),
            r is Some == regs_of(dirty@.subrange(0, k as int)).contains_key(n as nat),
            r matches Some(v) ==> v as int == regs_of(dirty@.subrange(0, k as int))[n as nat],
        decreases dirty@.len() - k,
    {
        proof {
            proofs::lemma_regs_of_step(dirty@, k as int);
        }
        if dirty[k].0 == n {
            r = Some(dirty[k].1);
        }
        k += 1;
    }
    proof {
        assert(dirty@.subrange(0, dirty@.len() as int) =~= dirty@);
    }
    r
}

} // verus!
