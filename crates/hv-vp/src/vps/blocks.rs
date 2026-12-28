// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the port needs of hv beside the directory's records, which hv's glue implements, and a
//! child VP's control block, which hv-vp builds on it (`child_block`).

use vstd::prelude::*;

use hv_hypercall::page::Page;
use hv_partition::ports::{HostRam, Stores};
#[cfg(verus_only)]
use hv_spec::abi;
#[cfg(verus_only)]
use hv_spec::state::Backend;
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::block::spec::controls_wf;
#[cfg(verus_only)]
use hv_virt::caps::CHILD_EXCEPTIONS;
#[cfg(verus_only)]
use hv_virt::caps::Caps;
use hv_virt::caps::Intercepts;
use hv_virt::event::Plan;
#[cfg(verus_only)]
use hv_virt::filter::FilterPolicy;
#[cfg(verus_only)]
use hv_virt::filter::spec::Filter;
use hv_virt::guest::{CHILD_CR0, Owned, Reg};
#[cfg(verus_only)]
use hv_virt::guest::{CHILD_CR4, CHILD_MCE};

use crate::directory::rearm::RearmCpus;
#[cfg(verus_only)]
use crate::directory::rearm::spec::marked;
#[cfg(verus_only)]
use crate::dispatch::CHILD_VP_TAG;
use crate::exits::{OWNED_CR0, OWNED_CR4, cr4_run};
use crate::switch::ChildFilter;
#[cfg(verus_only)]
use crate::switch::children_filter;
#[cfg(verus_only)]
use crate::tags::LAST_VP_TAG;

#[cfg(verus_only)]
use super::pages::PAGE_WORDS;

verus! {

/// CR0 as a VP reads it at reset: CD, NW, and ET (SDM Vol. 3A, Table 10-1).
pub const RESET_CR0: u64 = 0x6000_0010;

/// The intercepts that hv runs a child's VP with, where hv's CPUs force the exits `forced` on:
/// those, NMIs, and the exits that every child needs (`Intercepts::for_child`).
pub open spec fn child_intercepts(forced: Intercepts) -> Intercepts {
    Intercepts {
        external_interrupt: true,
        nmi: true,
        rdpmc: true,
        cr8: true,
        hlt: true,
        mwait: true,
        monitor: true,
        exceptions: forced.exceptions | CHILD_EXCEPTIONS,
        ..forced
    }
}

/// `f` is the filter that `K` gives every child (`Blocks::filter`). Opaque, so that what the
/// directory says of a parked record (`record::Record::parkable`) only carries it.
#[verifier::opaque]
pub open spec fn filtered<B: ControlBlock, K: Blocks<B>>(f: Filter) -> bool {
    f == K::filter().view()
}

/// What the port needs of hv beside the directory's records, which hv's glue implements: a new
/// control block and the exits that the CPUs force, on which the verified `child_block` builds a
/// child VP's control block, the root's memory, the CPU's CPUID, the TSC, and host RAM, and a way
/// to stop, whose verified default hv keeps.
pub trait Blocks<B: ControlBlock> {
    /// The capabilities of hv's CPUs, which every CPU that runs a VP has.
    spec fn caps() -> Caps;

    /// The filter that every child's control block has (`fresh`). It never changes once hv runs
    /// partitions.
    spec fn filter() -> ChildFilter;

    /// `filter`, by which a dispatch refuses a CPU that doesn't switch IA32_SPEC_CTRL where the
    /// children reach it (`dispatch::Refusal::Cpu`).
    fn child_filter() -> (f: ChildFilter)
        ensures
            f == Self::filter(),
    ;

    /// A new control block in the frame at physical address `region`, for a child's VP: inactive
    /// and never launched, canonical, and without a guest timer (hv-vmx's verified `Block::new`),
    /// with the children's shared filter (`filter`), which every CPU can use, as the glue's
    /// placement of its bitmaps makes it.
    ///
    /// # Safety
    ///
    /// `region` is a frame that the caller just took from hv's pool for the block.
    unsafe fn fresh(region: u64) -> (b: B)
        ensures
            b.placement().id == region,
            b.placement().cpu is None,
            !b.placement().launched,
            b.placement().child,
            b.canonical(),
            b.guest().timer is None,
            b.filter_ok(Self::caps()),
            b.guest().filter == Self::filter().view(),
    ;

    /// Lets go of control block `b`, a child's VP's that no CPU runs, as its VP goes, before its
    /// frame goes back to hv's pool (DeleteVp, or a CreateVp that fails): what hv's glue holds for
    /// it of the hardware goes with it (hv-svm's claim on its VMCB, hv-vmx's VMCS region).
    fn retire(b: B)
        requires
            b.placement().cpu is None,
    ;

    /// The exits that hv's CPUs force on, which hv checked at boot that its CPUs allow together
    /// with the exits that a child needs, and that the CPUs have every VP tag that a child's VP
    /// takes (`tags`).
    fn forced() -> (x: Intercepts)
        ensures
            Self::caps().allows(child_intercepts(x)),
            LAST_VP_TAG <= Self::caps().max_vp_tag,
    ;

    /// Copies the root's page `page`, by page number, into `out`. The root may write the page at
    /// any time, so the copy may hold any bytes.
    fn read_root(page: u64, out: &mut Page);

    /// Copies `bytes`, at most a page of them, to the start of the root's page `page`, by page
    /// number.
    ///
    /// # Safety
    ///
    /// `page` is the root's RAM, which the partition table checks against its frame table.
    unsafe fn write_root(page: u64, bytes: &[u8]);

    /// Stores `value`, in one 8-byte store, in word `index` of the root's page `stores.page()`, by
    /// page number, and records the store in `stores`'s log: the only way to add to one
    /// (hv-partition's `ports::Stores`), so that a writer's log is the stores that it made through
    /// it. The verified writers in `pages` order their stores, which x86's store order keeps.
    ///
    /// # Safety
    ///
    /// `stores.page()` is the root's RAM, which the partition table checks against its frame
    /// table.
    unsafe fn write_root_word(stores: &mut Stores, index: usize, value: u64)
        requires
            index < PAGE_WORDS,
        ensures
            final(stores).page() == old(stores).page(),
            final(stores).log() == old(stores).log().push((index as nat, value)),
    ;

    /// The backend of hv's processors, which gives their hypercall instruction.
    spec fn backend() -> Backend;

    /// The hypercall instruction of hv's processors (hv-spec's `pages::hypercall_instruction`):
    /// `VMMCALL` on AMD's and Hygon's, `VMCALL` on the others.
    fn hypercall_instruction() -> (i: [u8; 3])
        ensures
            i == abi::pages::hypercall_instruction(Self::backend()),
    ;

    /// CPUID leaf `leaf`, subleaf `subleaf`, as hv's CPUs give it to a child before hv's own
    /// choices (hv-spec's `abi::host_cpuid`): EAX, EBX, ECX, and EDX. hv's CPUs report the same
    /// features and XSAVE layout, so the subleaf of an XSAVE component in leaf 0Dh is its layout
    /// (hv-spec's `xsave::layout`).
    fn cpuid(leaf: u32, subleaf: u32) -> (r: [u32; 4])
        ensures
            abi::host_cpuid((leaf as nat, subleaf as nat)) == (
                r[0] as nat,
                r[1] as nat,
                r[2] as nat,
                r[3] as nat,
            ),
            leaf == 0xd && 2 <= subleaf <= abi::xsave::MAX_COMPONENT ==> abi::xsave::layout(
                subleaf as nat,
            ) == (r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat),
    ;

    /// The host's TSC, now.
    fn tsc() -> u64;

    /// Interrupts directory CPU `cpu`, a remote runner observed after an accepted addressed
    /// delivery released the side. It only signals `cpu` and returns without waiting for it: the
    /// partition table may still be locked, and `cpu` may need that lock to leave its run.
    fn kick_runner(cpu: usize);

    /// Adds the mask to the kicks deferred until the table unlocks. Bit `b` of word `w` names
    /// directory CPU `64*w + b`. The offset is published and no APIC lock is held.
    fn defer_tsc_rearms(words: &[u64], observed: RearmCpus)
        requires
            forall|c: nat| #[trigger] marked(words@, c) <==> observed@.contains(c),
    ;

    /// Host RAM as hv's direct map shows it.
    type Ram: HostRam;

    /// Host RAM through hv's direct map: TranslateGva's walk reads a child's page tables through it
    /// (hv-partition's `SpaceMemory`), each word at most once per call (hv-guest's `Memo`), since
    /// the child may write its RAM meanwhile.
    fn ram() -> Self::Ram;

    /// Stops hv on this CPU for good: the directory contradicts the port. hv keeps this verified
    /// loop; a host test's implementation panics instead, so that a test that reaches it fails
    /// rather than hangs.
    #[verifier::exec_allows_no_decreases_clause]
    #[allow(clippy::empty_loop, reason = "verified code has no spin-loop hint, and the CPU stops here")]
    fn stop()
        ensures
            false,
    {
        loop {
        }
    }
}

/// A child VP's control block in the frame at physical address `region`, inactive and never
/// launched, for the partition whose nested tables' root is at physical address `nested_root`,
/// with VP tag `vp_tag`, a child's (`tags`), which hv's CPUs can load: with the intercepts that a
/// child can't turn off, which hv's CPUs allow, hv owning the child's bits of CR0 and CR4, CR0 and
/// CR4 as a VP reads them at reset, with the bits that the backend keeps set
/// (`ControlBlock::fixed`), nothing to inject, and the children's shared filter, on top of what
/// hv's glue provides (`Blocks::fresh`, `Blocks::forced`): a canonical block whose controls every
/// CPU with hv's capabilities accepts (`controls_wf`). The port sets the rest of the reset state.
///
/// # Safety
///
/// `region` is a frame that the caller just took from hv's pool for the block.
pub unsafe fn child_block<B: ControlBlock, K: Blocks<B>>(
    region: u64,
    nested_root: u64,
    vp_tag: u64,
) -> (b: B)
    requires
        nested_root % 4096 == 0,
        nested_root >> K::caps().phys_width == 0,
        CHILD_VP_TAG <= vp_tag <= LAST_VP_TAG,
    ensures
        b.placement().id == region,
        b.placement().cpu is None,
        !b.placement().launched,
        b.placement().child,
        b.guest().intercepts.child_safe(),
        K::caps().allows(b.guest().intercepts),
        b.guest().child_owned(),
        b.guest().nested_root == nested_root,
        b.guest().vp_tag == vp_tag,
        b.guest().cr0_owned == (Owned { mask: OWNED_CR0, shadow: RESET_CR0 & OWNED_CR0 }),
        b.guest().cr4_owned == (Owned { mask: OWNED_CR4, shadow: 0 }),
        b.guest().cr0_owned.visible(b.guest().reg(Reg::Cr0)) == RESET_CR0,
        b.guest().cr4_owned.visible(b.guest().reg(Reg::Cr4)) == 0,
        b.guest().reg(Reg::Cr0) == 0x10 | B::spec_fixed().cr0,
        b.guest().reg(Reg::Cr4) == cr4_run(0, B::spec_fixed().cr4),
        b.guest().injection is None,
        filtered::<B, K>(b.guest().filter),
        children_filter(b.guest().filter),
        b.canonical(),
        controls_wf(&b, K::caps()),
{
    // SAFETY: as the caller guarantees.
    let mut b = unsafe { K::fresh(region) };
    b.set_translation(nested_root, vp_tag);
    let forced = K::forced();
    b.set_intercepts(Intercepts { nmi: true, ..forced }.for_child());
    b.set_plan(Plan { inject: None, interrupt_window: false, nmi_window: false });
    b.set_cr_ownership(
        Owned { mask: OWNED_CR0, shadow: RESET_CR0 & OWNED_CR0 },
        Owned { mask: OWNED_CR4, shadow: 0 },
    );
    let fixed = B::fixed();
    b.set_reg(Reg::Cr0, (RESET_CR0 & !CHILD_CR0) | fixed.cr0);
    b.set_reg(Reg::Cr4, cr4_run(0, fixed.cr4));
    proof {
        let (f0, f4) = (fixed.cr0, fixed.cr4);
        reveal(filtered);
        reveal(children_filter);
        B::lemma_fixed();
        assert(OWNED_CR0 & CHILD_CR0 == CHILD_CR0) by (compute_only);
        assert(OWNED_CR4 & CHILD_CR4 == CHILD_CR4 && OWNED_CR4 & CHILD_MCE == CHILD_MCE)
            by (compute_only);
        assert(OWNED_CR0 == 0xe000_0020 && OWNED_CR4 == 0x1_0388_6040 && CHILD_MCE == 0x40)
            by (compute_only);
        assert(RESET_CR0 == 0x6000_0010 && RESET_CR0 & !CHILD_CR0 == 0x10) by (compute_only);
        assert(((0x10u64 | f0) & !0xe000_0020u64) | ((0x6000_0010u64 & 0xe000_0020u64)
            & 0xe000_0020u64) == 0x6000_0010u64) by (bit_vector)
            requires
                f0 & !0x20u64 == 0,
        ;
        let run = (0u64 & !0x1_0388_6040u64) | 0x40 | f4;
        assert((run & !0x1_0388_6040u64) | (0u64 & 0x1_0388_6040u64) == 0 && run & 0x40 == 0x40)
            by (bit_vector)
            requires
                run == (0u64 & !0x1_0388_6040u64) | 0x40 | f4,
                f4 & !0x2000u64 == 0,
        ;
    }
    b
}

} // verus!
