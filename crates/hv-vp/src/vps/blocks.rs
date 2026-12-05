// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the port needs of hv beside the directory's records, which hv's glue implements, and a
//! child VP's control block, which hv-vp builds on it (`child_block`).

use vstd::prelude::*;

use hv_hypercall::page::Page;
use hv_partition::ports::HostRam;
#[cfg(verus_only)]
use hv_partition::root::cr::{CR0_NE, CR4_VMXE};
use hv_partition::root::cr::{actual_cr0, actual_cr4};
#[cfg(verus_only)]
use hv_spec::abi;
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::caps::CHILD_EXCEPTIONS;
#[cfg(verus_only)]
use hv_virt::caps::Caps;
use hv_virt::caps::Intercepts;
use hv_virt::event::Plan;
use hv_virt::guest::{CHILD_CR0, Owned, Reg};
#[cfg(verus_only)]
use hv_virt::guest::{CHILD_CR4, Fixed};

use crate::dispatch::CHILD_VPID;
use crate::exits::{OWNED_CR0, OWNED_CR4};

verus! {

/// CR0 as a VP reads it at reset: CD, NW, and ET (SDM Vol. 3A, Table 10-1).
pub const RESET_CR0: u64 = 0x6000_0010;

/// The bits that VMX operation keeps set in a VP's actual CR0, CR4, and IA32_EFER (hv-virt's
/// `Fixed`): CR0.NE and CR4.VMXE, which `actual_cr0` and `actual_cr4` add.
pub open spec fn vmx_fixed() -> Fixed {
    Fixed { cr0: CR0_NE, cr4: CR4_VMXE, efer: 0 }
}

/// The intercepts that hv runs a child's VP with, where hv's CPUs force the exits `forced` on:
/// those, NMIs, and the exits that every child needs (`Intercepts::for_child`).
pub open spec fn child_intercepts(forced: Intercepts) -> Intercepts {
    Intercepts {
        external_interrupt: true,
        nmi: true,
        rdpmc: true,
        cr8: true,
        hlt: true,
        exceptions: forced.exceptions | CHILD_EXCEPTIONS,
        ..forced
    }
}

/// What the port needs of hv beside the directory's records, which hv's glue implements: a new
/// control block and the exits that the CPUs force, on which the verified `child_block` builds a
/// child VP's control block, the root's memory, the CPU's CPUID, the TSC, and host RAM.
pub trait Blocks<B: ControlBlock> {
    /// The capabilities of hv's CPUs, which every CPU that runs a VP has.
    spec fn caps() -> Caps;

    /// A new control block in the frame at physical address `region`, for a child's VP: inactive
    /// and never launched, with the children's shared filter (hv-vmx's verified `Block::new`).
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
    ;

    /// The exits that hv's CPUs force on, which hv checked at boot that its CPUs allow together
    /// with the exits that a child needs.
    fn forced() -> (x: Intercepts)
        ensures
            Self::caps().allows(child_intercepts(x)),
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

    /// Host RAM as hv's direct map shows it.
    type Ram: HostRam;

    /// Host RAM through hv's direct map: TranslateGva's walk reads a child's page tables through it
    /// (hv-partition's `SpaceMemory`), each word at most once per call (hv-guest's `Memo`), since
    /// the child may write its RAM meanwhile.
    fn ram() -> Self::Ram;
}

/// A child VP's control block in the frame at physical address `region`, inactive and never
/// launched, for the partition whose nested tables' root is at physical address `ept`: with the
/// intercepts that a child can't turn off, which hv's CPUs allow, hv owning the child's bits of CR0
/// and CR4, CR0 and CR4 as a VP reads them at reset, nothing to inject, and the children's shared
/// filter and VP tag, on top of what hv's glue provides (`Blocks::fresh`, `Blocks::forced`). The
/// port sets the rest of the reset state.
///
/// # Safety
///
/// `region` is a frame that the caller just took from hv's pool for the block.
pub unsafe fn child_block<B: ControlBlock, K: Blocks<B>>(region: u64, ept: u64) -> (b: B)
    ensures
        b.placement().id == region,
        b.placement().cpu is None,
        !b.placement().launched,
        b.placement().child,
        b.guest().intercepts.child_safe(),
        K::caps().allows(b.guest().intercepts),
        b.guest().child_owned(),
        b.guest().nested_root == ept,
        b.guest().vp_tag == CHILD_VPID,
        b.guest().cr0_owned.visible(b.guest().reg(Reg::Cr0)) == RESET_CR0,
        b.guest().cr4_owned.visible(b.guest().reg(Reg::Cr4)) == 0,
        b.guest().reg(Reg::Cr0) == 0x30 && b.guest().reg(Reg::Cr4) == 0x2000,
        b.guest().injection is None,
{
    // SAFETY: as the caller guarantees.
    let mut b = unsafe { K::fresh(region) };
    b.set_translation(ept, CHILD_VPID);
    b.set_intercepts(Intercepts { nmi: true, ..K::forced() }.for_child());
    b.set_plan(Plan { inject: None, interrupt_window: false, nmi_window: false });
    b.set_cr_ownership(
        Owned { mask: OWNED_CR0, shadow: RESET_CR0 & OWNED_CR0 },
        Owned { mask: OWNED_CR4, shadow: 0 },
    );
    b.set_reg(Reg::Cr0, actual_cr0(RESET_CR0 & !CHILD_CR0));
    b.set_reg(Reg::Cr4, actual_cr4(0, CR4_VMXE));
    proof {
        assert(OWNED_CR0 & CHILD_CR0 == CHILD_CR0) by (compute_only);
        assert(OWNED_CR4 & CHILD_CR4 == CHILD_CR4) by (compute_only);
        assert((Owned { mask: OWNED_CR0, shadow: RESET_CR0 & OWNED_CR0 }).visible(
            hv_partition::root::cr::spec::actual_cr0(RESET_CR0 & !CHILD_CR0),
        ) == RESET_CR0) by (compute_only);
        assert((Owned { mask: OWNED_CR4, shadow: 0 }).visible(
            hv_partition::root::cr::spec::actual_cr4(0, CR4_VMXE),
        ) == 0) by (compute_only);
        assert(hv_partition::root::cr::spec::actual_cr0(RESET_CR0 & !CHILD_CR0) == 0x30)
            by (compute_only);
        assert(hv_partition::root::cr::spec::actual_cr4(0, CR4_VMXE) == 0x2000) by (compute_only);
    }
    b
}

} // verus!
