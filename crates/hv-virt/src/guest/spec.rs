// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use crate::caps::Intercepts;
use crate::event::{Injection, Interruptibility, Plan};
use crate::exit::Exit;
use crate::filter::spec::Filter;

use super::*;

verus! {

/// A control block's guest state and controls, as hv sees them.
pub struct Guest {
    /// The registers. A register absent from the map is 0.
    pub regs: Map<Reg, u64>,
    pub activity: Activity,
    /// Interrupts and NMIs wait for one more instruction, after STI, MOV SS, or POP SS.
    pub shadow: bool,
    /// An NMI handler runs and hasn't returned yet (IRET).
    pub nmi_blocked: bool,
    /// The event that the next entry injects.
    pub injection: Option<Injection>,
    pub interrupt_window: bool,
    pub nmi_window: bool,
    pub intercepts: Intercepts,
    /// The MSR accesses and the port I/O that exit.
    pub filter: Filter,
    /// The bits of CR0 and CR4 that hv owns. `regs` holds the registers' actual values.
    pub cr0_owned: Owned,
    pub cr4_owned: Owned,
    /// The guest timer's deadline, in the CPU's TSC ticks (not the guest's), if hv armed it.
    pub timer: Option<u64>,
    /// What the guest's TSC adds to the CPU's, modulo 2^64 (VMX: TSC offsetting; SVM:
    /// TSC_OFFSET): RDTSC, RDTSCP, and reads of IA32_TIME_STAMP_COUNTER that don't exit return the
    /// CPU's TSC plus the offset. A child's offset is its partition's, and the root's is 0. Writes
    /// aren't offset (VMX: one that doesn't exit sets the CPU's TSC), so a child's filter
    /// intercepts them.
    pub tsc_offset: u64,
    /// The physical address of the root of the partition's nested tables, which is also the tag
    /// under which CPUs cache the partition's translations (VMX: the EPT root; SVM: nCR3).
    pub nested_root: u64,
    /// The VP's tag for its guest-linear translations (VMX: its VPID; SVM: its ASID).
    pub vp_tag: u64,
}

impl Guest {
    pub open spec fn reg(self, r: Reg) -> u64 {
        if self.regs.contains_key(r) {
            self.regs[r]
        } else {
            0
        }
    }

    pub open spec fn with_reg(self, r: Reg, v: u64) -> Guest {
        Guest { regs: self.regs.insert(r, v), ..self }
    }

    /// What blocks events: RFLAGS.IF (bit 9), the shadow, and NMI blocking.
    pub open spec fn interruptibility(self) -> Interruptibility {
        Interruptibility {
            interrupt_flag: self.reg(Reg::Rflags) & 0x200 != 0,
            shadow: self.shadow,
            nmi_blocked: self.nmi_blocked,
        }
    }

    /// The guest with plan `p` for its next entry.
    pub open spec fn with_plan(self, p: Plan) -> Guest {
        Guest {
            injection: p.inject,
            interrupt_window: p.interrupt_window,
            nmi_window: p.nmi_window,
            ..self
        }
    }

    /// hv owns the bits of CR0 and CR4 that a child must never change natively (`CHILD_CR0`,
    /// `CHILD_CR4`).
    pub open spec fn child_owned(self) -> bool {
        self.cr0_owned.owns(CHILD_CR0) && self.cr4_owned.owns(CHILD_CR4)
    }

    /// A run of the guest can end in exit `e`: the exits that hv turns on or off happen only
    /// while on, the windows and the guest timer only when requested, MSR accesses and port I/O
    /// only where the filter intercepts them, and control-register accesses only to CR8 while its
    /// exits are on, or to CR0 or CR4 while hv owns some of its bits.
    pub open spec fn allows_exit(self, e: Exit) -> bool {
        match e {
            Exit::ExternalInterrupt => self.intercepts.external_interrupt,
            Exit::Nmi => self.intercepts.nmi,
            Exit::Hlt => self.intercepts.hlt,
            Exit::Mwait => self.intercepts.mwait,
            Exit::Monitor => self.intercepts.monitor,
            Exit::Pause => self.intercepts.pause,
            Exit::Wbinvd => self.intercepts.wbinvd,
            Exit::Rdpmc => self.intercepts.rdpmc,
            Exit::Exception { vector, .. } => vector < 32 && self.intercepts.exceptions & (1u32
                << vector) != 0,
            Exit::InterruptWindow => self.interrupt_window,
            Exit::NmiWindow => self.nmi_window,
            Exit::TimerExpired => self.timer is Some,
            Exit::Msr { msr, write } => (self.filter.msr)(msr, write),
            Exit::PortIo { port, size, .. } => self.filter.port_io_exits(port, size),
            Exit::CrAccess { cr, .. } => {
                ||| cr == 8 && self.intercepts.cr8
                ||| cr == 0 && self.cr0_owned.mask != 0
                ||| cr == 4 && self.cr4_owned.mask != 0
            },
            _ => true,
        }
    }
}

/// What an entry and the guest's run until the next exit change: the registers, the activity,
/// and the blocking, which the guest's own execution changes, and the injection, which the entry
/// delivers or the exit reports as interrupted (`ExitInfo::interrupted`). The controls stay, and
/// so do the bits of CR0 and CR4 that hv owns, which the guest can't change (`Owned`).
pub open spec fn ran(pre: Guest, post: Guest) -> bool {
    &&& post.injection is None
    &&& post.interrupt_window == pre.interrupt_window
    &&& post.nmi_window == pre.nmi_window
    &&& post.intercepts == pre.intercepts
    &&& post.filter == pre.filter
    &&& post.cr0_owned == pre.cr0_owned
    &&& post.cr4_owned == pre.cr4_owned
    &&& post.reg(Reg::Cr0) & pre.cr0_owned.mask == pre.reg(Reg::Cr0) & pre.cr0_owned.mask
    &&& post.reg(Reg::Cr4) & pre.cr4_owned.mask == pre.reg(Reg::Cr4) & pre.cr4_owned.mask
    &&& post.timer == pre.timer
    &&& post.tsc_offset == pre.tsc_offset
    &&& post.nested_root == pre.nested_root
    &&& post.vp_tag == pre.vp_tag
}

impl View for Activity {
    type V = hv_spec::state::Activity;

    /// hv-spec's activity: a halted VP is active there, since halting is the guest's own
    /// business until an event wakes it.
    open spec fn view(&self) -> hv_spec::state::Activity {
        match self {
            Activity::Active | Activity::Halted => hv_spec::state::Activity::Active,
            Activity::WaitForSipi => hv_spec::state::Activity::WaitForSipi,
            Activity::Shutdown => hv_spec::state::Activity::Shutdown,
        }
    }
}

} // verus!
