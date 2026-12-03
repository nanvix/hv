// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the port needs of hv beside the directory's records, which hv's glue implements.

use vstd::prelude::*;

use hv_hypercall::page::Page;
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::caps::Caps;

#[cfg(verus_only)]
use crate::dispatch::CHILD_VPID;

verus! {

/// What the port needs of hv beside the directory's records, which hv's glue implements: a new
/// VP's control block, the root's memory, the CPU's CPUID, and the TSC.
pub trait Blocks<B: ControlBlock> {
    /// The capabilities of hv's CPUs, which every CPU that runs a VP has.
    spec fn caps() -> Caps;

    /// A child VP's control block in the frame at physical address `region`, inactive and never
    /// launched, for the partition whose nested tables' root is at physical address `ept`: with
    /// the intercepts that a child can't turn off, which hv's CPUs allow, hv owning the child's
    /// bits of CR0 and CR4, CR0 and CR4 as a VP reads them at reset, and the children's shared
    /// filter and VP tag. The port sets the rest of the reset state.
    ///
    /// # Safety
    ///
    /// `region` is a frame that the caller just took from hv's pool for the block.
    unsafe fn block(region: u64, ept: u64) -> (b: B)
        ensures
            b.placement().id == region,
            b.placement().cpu is None,
            !b.placement().launched,
            b.placement().child,
            b.guest().intercepts.child_safe(),
            Self::caps().allows(b.guest().intercepts),
            b.guest().child_owned(),
            b.guest().nested_root == ept,
            b.guest().vp_tag == CHILD_VPID,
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

    /// CPUID leaf `leaf`, subleaf `subleaf`, on this CPU: EAX, EBX, ECX, and EDX. hv's CPUs report
    /// the same XSAVE layout.
    fn cpuid(leaf: u32, subleaf: u32) -> [u32; 4];

    /// The host's TSC, now.
    fn tsc() -> u64;
}

} // verus!
