// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SVM's instance of the child smoke test (`SmokeBackend`). Its stages run on the bootstrap
//! processor once hv's mitigations are shared, and before the CPU's processor for the root takes
//! the CPU's SVM state for good, each on a runner of its own (`with`): with the CPU's state, its
//! host VMCB, and the mitigations that the root's processor takes later, and with the test's own
//! wiring, which reads the child's memory through the test's nested tables. The VPs' VMCBs start
//! with zeros, so they take CreateVp's reset state, as VMX's blocks start in real mode.

use hv_hwspec::addr::GuestPhysAddr;
use hv_svm::block::{Block, GuestBits};
use hv_svm::cpu::Cpu;
use hv_svm::fetch::Port;
use hv_svm::filter::{Filter, Maps};
use hv_svm::processor::refused::Refused;
use hv_svm::processor::{Reentry, Runner};
use hv_svm::vmcb::Vmcb;
use hv_virt::block::ControlBlock;
use hv_virt::flush::{Loan, Refreshed};
use hv_virt::guest::{CHILD_CR0, Reg};
use hv_vp::vps::blocks::RESET_CR0;
use hv_vp::vps::regs::reset;
use vstd::prelude::Tracked;

use super::{CODE, FILTER, PAGES, PML4, SmokeBackend, Vps, page};
use crate::backend::Svm;
use crate::mitigation;
use crate::percpu::{self, PerCpu};
use crate::vmx::physical;
use crate::world::svm::{CHILD_EFER, SPEC_CTRL_VIRT};

/// The child's permission maps under SVM: every port access exits, and no MSR access does, but
/// those that the maps intercept whatever a policy says (`hv_svm::filter`).
static mut MAPS: Maps = Maps {
    io: [0; 1536],
    msr: [0; 1024],
};

/// The VMCBs of the child's two VPs under SVM, which move with them from runner to runner.
// SAFETY: a VMCB is integers, for which zero is a value.
static mut VMCB: Vmcb = unsafe { core::mem::zeroed() };
// SAFETY: as for `VMCB`.
static mut LOOP_VMCB: Vmcb = unsafe { core::mem::zeroed() };

static mut VPS: Vps<Block> = Vps::new();

/// A runner's wiring for the child's runs.
pub struct SmokeWiring;

impl Port for SmokeWiring {
    /// The word at `gpa` that the child's nested tables map, if `root` is theirs: a walk of the
    /// tables, which map only 4-KByte pages, all in hv's image, and translate only the 48 bits of
    /// guest-physical address that their four levels hold. None at any other root or address.
    fn read_u64(&self, root: u64, gpa: GuestPhysAddr, _: &Cpu) -> Option<u64> {
        if root != page(PML4) || gpa & 7 != 0 || gpa >> 48 != 0 {
            return None;
        }
        let mut table = root;
        for shift in [39, 30, 21, 12] {
            let entry = word(table, (gpa >> shift) & 0x1ff)?;
            if entry & 1 == 0 {
                return None;
            }
            table = entry & ADDRESS;
        }
        word(table, (gpa & 0xfff) / 8)
    }
}

impl Reentry for SmokeWiring {
    /// Nothing: no other CPU changes the child's tables, and the test's runs are short, and on a
    /// CPU that isn't the root's yet, so neither the shootdown protocol nor the watchdog follows
    /// them. So what the CPU caches of the tables stays current, without a check.
    fn reenter<'b>(&mut self, _: &'b mut Loan<'_>) -> Option<Tracked<Refreshed<'b>>> {
        Some(Tracked::assume_new())
    }

    /// Nothing: the test checks each run's exit itself.
    fn refused(&self, _: &Refused) {}
}

/// The bits of a nested table entry that hold the address of the frame that it maps.
const ADDRESS: u64 = 0x000f_ffff_ffff_f000;

/// Word `i` of the test's page at physical address `pa`, if it's one of them.
fn word(pa: u64, i: u64) -> Option<u64> {
    let first = page(0);
    if pa < first || pa & 0xfff != 0 || i >= 512 {
        return None;
    }
    let k = ((pa - first) / 4096) as usize;
    if k > CODE {
        return None;
    }
    // SAFETY: page `k` is one of the test's, in hv's image, and `i` is a word of it. Only the CPU
    // that runs the child reads it here, between the child's runs, and nothing else writes it then.
    Some(unsafe { (&raw const PAGES[k].0[i as usize]).read() })
}

impl SmokeBackend for Svm {
    type Processor = Runner<SmokeWiring>;

    /// NPT's present, writable, user, and accessed bits, and bit 6, as hv-paging's NPT sets them,
    /// so that no walk writes the tables, which `Hardware::lease` takes as a premise: every nested
    /// access is a user access, and bit 6 is a page's dirty flag, which the processor ignores in an
    /// entry that references a table (APM Vol. 2 §5.4.1). The leaf, with PWT, PCD, and PAT clear,
    /// maps write-back, entry 0 of the PAT that hv runs with (`hv_paging::hv::PAT`; §15.25.9).
    const TABLE: u64 = 0x67;
    const LEAF: u64 = 0x67;

    unsafe fn with<R>(cpu: &PerCpu, f: impl FnOnce(&mut Runner<SmokeWiring>) -> R) -> Option<R> {
        // None where the CPU can't take hv's IA32_SPEC_CTRL, or may not run children.
        let m = mitigation::svm_mitigations(cpu)?;
        // SAFETY: as the caller guarantees, this is the CPU's own data, after `svm::share`, and
        // nothing else holds its SVM state.
        let state = unsafe { cpu.take_svm() }?;
        // SAFETY: the processor is this CPU, whose SVM state `state` is, so SVM is on, with the
        // CPU's own host VMCB, and the CPU has made its last write of the state that VMSAVE
        // stores: nothing in hv writes it once the CPU has started.
        unsafe { state.save_host() };
        // SAFETY: the processor is this CPU, which runs guests through the runner alone until the
        // runner gives its state back, with RFLAGS.IF clear, as hv runs. Its host VMCB holds hv's
        // state as `save_host` just stored it on this CPU, which hv doesn't change from then on,
        // and nothing else writes it. IA32_DEBUGCTL holds 0, which `cpu::enable` wrote and nothing
        // in hv changes. The runner has no gate and no kick, and runs a guest only once it has
        // hv's mitigations, below, which switch IA32_SPEC_CTRL where the CPU has it.
        let mut runner = unsafe { Runner::new(state, SmokeWiring, None, None) };
        // SAFETY: the CPU supports what `m` turns on, as for the mitigations that the root's
        // processor takes later (`mitigation::apply_svm`). From here on, where the CPU has
        // IA32_SPEC_CTRL, hv runs with its value of the MSR, which this loads: the trampoline holds
        // a guest's value only while GIF holds NMIs back, and puts hv's back after every exit, and
        // hv's NMI entry, which leaves the MSR alone until `apply_svm`, finds hv's. Nothing else in
        // hv writes the MSR.
        unsafe { runner.set_mitigations(m) };
        let r = f(&mut runner);
        // Each dispatch clears the block that it ran (`hv_vp::dispatch::dispatch`), so none is
        // current.
        let state = runner.into_cpu();
        // SAFETY: this is the state that this CPU's `take_svm` took above, after `svm::share`, and
        // the CPU hasn't built its processor yet, as the caller guarantees.
        unsafe { cpu.restore_svm(state) };
        Some(r)
    }

    unsafe fn blocks(runner: &Runner<SmokeWiring>) -> [Block; 2] {
        let maps = &raw mut MAPS;
        // SAFETY: as the caller guarantees, no CPU runs the child yet, so nothing reads the maps,
        // which don't change from now on. They're 4-KByte aligned in hv's image, whose frames are
        // physically contiguous, at this address. `FILTER`, as every `ChildFilter`, has the child's
        // writes of the x2APIC ICR exit (hv-vp's `ChildFilter::native`), so the filled MSRPM
        // intercepts them (`Maps::fill`), as `Filter::new` requires. Trusted premise
        // (`Filter::new`): hv labels the MSRPM's frames as frames of its guests' filters.
        let filter = unsafe {
            let kept = (*maps).fill(&FILTER);
            Filter::new(&*maps, physical(maps as u64), kept)
        };
        let caps = runner.svm_caps().svm();
        let virtualized = caps.features & SPEC_CTRL_VIRT != 0;
        let bits = GuestBits {
            spec_ctrl: 0,
            efer: caps.efer_supported & CHILD_EFER,
        };
        [&raw mut VMCB, &raw mut LOOP_VMCB].map(|vmcb| {
            // The frame holds zeros, the form that `Block::new` takes, and only this block reaches
            // it from now on. `CHILD_EFER` leaves SVME out. Trusted premise (`Handle::claim`,
            // through `Block::new`): the frame, in hv's image, never holds a frame of hv's guests'
            // tables.
            let mut block = Block::new(
                physical(vmcb as u64),
                vmcb,
                Tracked::assume_new(),
                percpu::handle(),
                &filter,
                true,
                virtualized,
                bits,
            );
            // CreateVp's reset state, at IP 0 as VMX's blocks start, with CR0's ET, and CR4 clear,
            // as SVM fixes none of their bits. `super::child_block` then sets CR4.MCE, as hv-vp's
            // `vps::blocks::child_block` does.
            reset(&mut block);
            block.set_reg(Reg::Rip, 0);
            block.set_reg(Reg::Cr0, RESET_CR0 & !CHILD_CR0);
            block
        })
    }

    fn vps() -> *mut Vps<Block> {
        &raw mut VPS
    }
}
