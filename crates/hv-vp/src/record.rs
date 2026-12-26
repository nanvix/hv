// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's VP's record: its control block and the state that hv keeps beside it, in a frame of
//! hv's pool that the VP's slot names (`directory`), with two more frames of the pool that it
//! reaches, its XSAVE area and its CPUID table. Whoever holds the VP's claim owns it.

use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;

use hv_partition::ports::NestedRoot;
use hv_partition::ports::vps::CpuidEntry;
#[cfg(verus_only)]
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;

use crate::apic::Local;
use crate::vps::policy::{Limits, RESET_LIMITS};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The most entries that a VP's CPUID table holds: hv-abi's `SET_CPUID_MAX`.
pub const CPUID_ENTRIES: usize = 127;

/// A VP's XSAVE area, a frame of hv's pool: the XSAVE components that hv switches for the VP, in
/// the compacted format.
pub type XsaveArea = [u8; 4096];

/// A VP's CPUID table, a frame of hv's pool.
pub type CpuidTable = [CpuidEntry; CPUID_ENTRIES];

/// A child's VP's record.
pub struct Record<B> {
    /// The VP's control block (VMX: its VMCS shadow, with the registers that the VMCS lacks; SVM:
    /// its VMCB, with the view's registers and bits that the VMCB lacks).
    pub block: B,
    /// The VP's token of the root of its partition's nested tables, which the control block names,
    /// from CreateVp until DeleteVp takes it (`take_root`): each entry shows it
    /// (`child::Host::refresh`), and no slot parks a record without it (`rooted`).
    pub root: Tracked<Option<NestedRoot>>,
    /// The delivery that the VP's next entry makes first: one that an exit interrupted, or an
    /// exception that hv reflects or raises (the ABI's pending-interruption register).
    pub redo: Option<Injection>,
    /// The delivery to redo is the PIC's interrupt, from a stage B VP's run page, which hv injected
    /// and an exit cut short: if an exit's handling displaces it, it goes back to the run page,
    /// never to the vLAPIC (`child::Pic`). hv sets it along with `redo`, which a run does as each of
    /// its entries ends. A write of the VP's PIC origin sets it alone (`vps::regs::write_origin`):
    /// it counts only while `redo` is an external interrupt from vector 16 (`child::pic_of`).
    pub redo_pic: bool,
    /// The exception that the VMM asks hv to deliver at the VP's next entry, as an emulator raises
    /// it: the ABI's pending event 0, in its TLFS format (`PendingException`), or 0 if none.
    pub event0: u128,
    /// The VP's task priority (CR8), from 0 to 15: virtual, since the root owns the physical one.
    /// A stage B VP's CR8 is the class of the TPR that its APIC side holds, which the guest's and
    /// the VMM's writes of CR8 and the TPR change (hv-spec's `abi::apic::derived`): for one, this
    /// is only a copy of that class, which each dispatch that runs the VP or lets it sleep takes
    /// from the side as it returns, for the VP's register page and exit message
    /// (`child::Host::shown`). No entry loads it, and GetVpRegisters and the guest's MOV from CR8
    /// read the TPR's class from the side instead, as hv-spec's reads do.
    pub cr8: u8,
    /// The CPU that ran the VP last, while the translations that it may hold for the VP under the
    /// VP's tag stay current: none once the VP's registers or state are set from outside, which
    /// can change its paging state without the invalidation that the guest's own change would
    /// bring (`dispatch`), as the setters' contracts say (`vps::regs::set`, `regs::activate`,
    /// `vps::xsave::set_state`).
    pub last_cpu: Option<u64>,
    /// The VP's run page in the root's memory, by page number: its control page, then its
    /// register page. It never changes.
    pub run_page: [u64; 2],
    /// The VP's XCR0 (the ABI's XFEM).
    pub xcr0: u64,
    /// The VP's values of the MSRs that hv switches around a dispatch's run, in
    /// `switch::SWITCHED_MSRS`'s order. Under SVM, the control block holds the SYSCALL MSRs and
    /// KernelGsBase too (`Guest::syscall`), for VMLOAD and VMSAVE to move: hv's glue copies them
    /// there from this array before the run, and back after it, rather than switching them with
    /// WRMSR and RDMSR. Between dispatches, this array has the VP's values, and the block's may be
    /// old.
    pub msrs: [u64; 7],
    /// The VP's MTRRs, which its VMM emulates, so hv only keeps their values: IA32_MTRR_DEF_TYPE,
    /// the variable ranges' 8 bases, then their 8 masks, and the 11 fixed ranges, in the ABI's
    /// order.
    pub mtrrs: [u64; 28],
    /// The physical address of the VP's XSAVE area, and the permission to reach it.
    pub xsave: u64,
    pub xsave_perm: Tracked<PointsTo<XsaveArea>>,
    /// The physical address of the VP's CPUID table, the number of its entries in use, and the
    /// permission to reach it.
    pub cpuid: u64,
    pub cpuid_len: u32,
    pub cpuid_perm: Tracked<PointsTo<CpuidTable>>,
    /// What the VP's CPUID table lets its registers hold, which DispatchVp checks the register
    /// page's dirty fields against, as SetVpRegisters does (`vps::policy::check`).
    pub limits: Limits,
    /// The VP's partition is a stage B one, whose APICs hv keeps: the VP's APIC side is in the
    /// record in setup (`side`), then in its slot (`crate::apic`). It never changes.
    pub apic: bool,
    /// A stage B VP's APIC side while its partition is in setup, which the port owns with the
    /// record through its claim, so that only the port's calls reach it (`vps`), and the slot holds
    /// none. FinalizePartition moves it into the VP's slot before it parks the record, where the
    /// VP's dispatches, its partition's IPIs, and its VMM's interrupts reach it (`crate::apic`). So
    /// a VMM's interrupt for the VP belongs in this side before FinalizePartition, under the port's
    /// claim, and in the slot's after it (`directory::slot::Slot::deliver`). `None` for a stage A
    /// VP, and once the side moved.
    pub side: Option<Local>,
}

impl<B> Record<B> {
    /// The record of a VP whose control block is `block`, with `root`, its token of the root of its
    /// partition's nested tables, with run page `run_page`, and the XSAVE
    /// area and the CPUID table at physical addresses `xsave` and `cpuid`, which `xsave_perm` and
    /// `cpuid_perm` reach, in a stage B partition if `apic`. The VP has no delivery to redo and no
    /// pending event, a task priority of 0, no CPU that ran it, the reset values of XCR0, the
    /// switched MSRs, and the MTRRs, an empty CPUID table, with its limits, and no APIC side in the
    /// record.
    #[allow(clippy::too_many_arguments, reason = "each area's address and permission")]
    pub fn new(
        block: B,
        root: Tracked<NestedRoot>,
        run_page: [u64; 2],
        xsave: u64,
        xsave_perm: Tracked<PointsTo<XsaveArea>>,
        cpuid: u64,
        cpuid_perm: Tracked<PointsTo<CpuidTable>>,
        apic: bool,
    ) -> (r: Self)
        ensures
            r.block == block,
            r.root@ == Some(root@),
            r.redo is None,
            !r.redo_pic,
            r.event0 == 0,
            r.cr8 == 0,
            r.last_cpu is None,
            r.run_page == run_page,
            r.xcr0 == 1,
            forall|k: int| 0 <= k < 7 ==> #[trigger] r.msrs[k] == 0,
            forall|k: int| 0 <= k < 28 ==> #[trigger] r.mtrrs[k] == 0,
            r.xsave == xsave,
            r.xsave_perm == xsave_perm,
            r.cpuid == cpuid,
            r.cpuid_len == 0,
            r.cpuid_perm == cpuid_perm,
            r.limits == RESET_LIMITS,
            r.apic == apic,
            r.side is None,
    {
        proof {
            broadcast use vstd::array::axiom_spec_array_fill_for_copy_type;

        }
        let Tracked(root) = root;
        Record {
            block,
            root: Tracked(Some(root)),
            redo: None,
            redo_pic: false,
            event0: 0,
            cr8: 0,
            last_cpu: None,
            run_page,
            xcr0: 1,
            msrs: [0;7],
            mtrrs: [0;28],
            xsave,
            xsave_perm,
            cpuid,
            cpuid_len: 0,
            cpuid_perm,
            limits: RESET_LIMITS,
            apic,
            side: None,
        }
    }

    /// Sets the VP's limits to `limits`, as a new CPUID table gives them.
    pub fn set_limits(&mut self, limits: Limits)
        ensures
            *final(self) == (Record { limits, ..*old(self) }),
    {
        self.limits = limits;
    }

    /// Takes the VP's token of the root of its nested tables out of the record, for DeleteVp to give
    /// back: no slot parks the record after that (`rooted`), and no entry of it can show the token.
    pub fn take_root(&mut self) -> (root: Tracked<NestedRoot>)
        requires
            old(self).root@ is Some,
        ensures
            old(self).root@ == Some(root@),
            *final(self) == (Record { root: Tracked(None), ..*old(self) }),
    {
        let tracked root = self.root.borrow_mut().tracked_take();
        Tracked(root)
    }

    /// Takes the VP's APIC side out of the record, as FinalizePartition does to move it into the
    /// VP's slot.
    pub fn take_side(&mut self) -> (side: Option<Local>)
        ensures
            side == old(self).side,
            *final(self) == (Record { side: None, ..*old(self) }),
    {
        self.side.take()
    }

    /// Puts APIC side `side` in the record, as the port's calls that change a stage B VP's side in
    /// setup do once they took it (`take_side`).
    pub fn set_side(&mut self, side: Option<Local>)
        ensures
            *final(self) == (Record { side, ..*old(self) }),
    {
        self.side = side;
    }
}

} // verus!
