// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How VMCS fields encode hv-virt's view of a control block (`hv_virt::guest::spec::Guest`).

use hv_hwspec::vmx::controls::VmcsControls;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::guest::Activity;
use vstd::prelude::*;

verus! {

/// The attributes that hv-virt sees in a segment's access rights (SDM Vol. 3C §27.4.1): bits
/// 15:0, with P (bit 7) clear in an unusable segment (bit 16).
pub open spec fn attributes(ar: u32) -> u64 {
    if ar & 0x1_0000 != 0 {
        (ar & 0xff7f) as u64
    } else {
        (ar & 0xffff) as u64
    }
}

/// The activity that activity state `state` is (§27.4.2): active (0), HLT (1), shutdown (2), or
/// wait-for-SIPI (3). hv never enters a guest in the last two, so neither reaches a VMCS.
pub open spec fn activity(state: u32) -> Activity {
    match state {
        0 => Activity::Active,
        1 => Activity::Halted,
        3 => Activity::WaitForSipi,
        _ => Activity::Shutdown,
    }
}

/// The injection that the VM-entry interruption information `event`, exception error code
/// `error_code`, and instruction length `length` describe (§27.8.3): none unless bit 31 is set;
/// otherwise by the interruption type in bits 10:8, with the vector in bits 7:0. An exception
/// delivers its error code if bit 11 is set.
pub open spec fn injection(event: u32, error_code: u32, length: u32) -> Option<Injection> {
    let vector = (event & 0xff) as u8;
    if event & 0x8000_0000 == 0 {
        None
    } else {
        match (event >> 8) & 7 {
            0 => Some(Injection::Interrupt { vector }),
            2 => Some(Injection::Nmi),
            3 => Some(
                Injection::Exception {
                    vector,
                    error_code: if event & 0x800 != 0 {
                        Some(error_code)
                    } else {
                        None
                    },
                },
            ),
            4 => Some(Injection::Software { vector, insn_len: length as u8, exception: false }),
            5 | 6 => Some(Injection::Software { vector, insn_len: length as u8, exception: true }),
            _ => None,
        }
    }
}

/// What blocks events in interruptibility state `intr` (§27.4.2): blocking by STI (bit 0) or by
/// MOV SS (bit 1) is hv-virt's shadow.
pub open spec fn shadow(intr: u32) -> bool {
    intr & 3 != 0
}

/// Blocking by NMI (bit 3).
pub open spec fn nmi_blocked(intr: u32) -> bool {
    intr & 8 != 0
}

/// The exits that the pin-based, primary, and secondary processor-based controls `pin`, `proc1`,
/// and `proc2` turn on, with exception bitmap `exceptions` (§27.6.1, §27.6.2, §27.6.3).
pub open spec fn intercepts(pin: u32, proc1: u32, proc2: u32, exceptions: u32) -> Intercepts {
    Intercepts {
        external_interrupt: pin & 1 != 0,
        nmi: pin & 8 != 0,
        hlt: proc1 & 0x80 != 0,
        mwait: proc1 & 0x400 != 0,
        monitor: proc1 & 0x2000_0000 != 0,
        pause: proc1 & 0x4000_0000 != 0,
        wbinvd: proc2 & 0x40 != 0,
        rdpmc: proc1 & 0x800 != 0,
        cr8: proc1 & 0x18_0000 == 0x18_0000,
        exceptions,
    }
}

/// Interrupt-window exiting (primary bit 2).
pub open spec fn interrupt_window(proc1: u32) -> bool {
    proc1 & 4 != 0
}

/// NMI-window exiting (primary bit 22).
pub open spec fn nmi_window(proc1: u32) -> bool {
    proc1 & 0x40_0000 != 0
}

/// Controls `c` with the "IA-32e mode guest" VM-entry control (bit 9) as the guest's EFER.LMA
/// (bit 10 of `efer`) says: VM entry requires the two to agree for a guest that loads IA32_EFER,
/// as hv's do (§29.3.1.1), and VM exits store LMA into the control (IA32_VMX_MISC[5]). So the
/// guest's EFER decides the control, whether a setter wrote EFER or the guest changed modes.
pub open spec fn in_mode(c: VmcsControls, efer: u64) -> VmcsControls {
    VmcsControls {
        entry: if efer & 0x400 != 0 {
            c.entry | 0x200
        } else {
            c.entry & !0x200
        },
        ..c
    }
}

} // verus!
