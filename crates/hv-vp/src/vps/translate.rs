// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TranslateGva's walk (docs/abi.md, "Translation and events"): a VP's guest page tables, walked
//! by hv-guest's verified walker as an access with the call's checks would in the VP's state,
//! through the child's address space. The walk uses the paging features of hv's CPUs, as a
//! hardware walk does whatever the child's CPUID reports. It reads each word of the child's memory
//! at most once (hv-guest's `Memo`), so it follows one memory whatever the child writes meanwhile,
//! and its result is hv-spec's `translate::walk` through the words that it read.

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_abi_verus::event::translate_result;
use hv_abi_verus::register::register_name as name;
use hv_guest::memo::RawReader;
use hv_guest::regs::Features;
#[cfg(verus_only)]
use hv_guest::translate::Mapping;
#[cfg(verus_only)]
use hv_guest::translation::Fault;
use hv_partition::guest::SpaceMemory;
use hv_partition::ports::{AddressSpace, HostRam};
use hv_virt::block::ControlBlock;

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

verus! {

/// A child's memory as the walk reads it, which also tells a guest frame that the child's address
/// space doesn't map from one that the child can't read.
pub trait ChildMemory: RawReader {
    /// The child's address space.
    spec fn aspace(&self) -> Map<Gfn, GuestMapping>;

    /// The walk can read a word exactly where the child's address space lets the child read it.
    proof fn lemma_readable(&self, gpa: u64)
        ensures
            self.readable(gpa) == translate::readable(self.aspace(), gpa as nat),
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
    /// bits 7:0), 1-GByte pages (CPUID.80000001H:EDX bit 26), and PSE-36 (CPUID.01H:EDX bit 17).
    pub fn new<B: ControlBlock, M: Blocks<B>>() -> (p: Paging) {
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
        };
        proof {
            proofs::lemma_features(widths[0], extended[3], basic[3], features);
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
