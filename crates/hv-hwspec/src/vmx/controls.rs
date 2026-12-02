// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX control fields (SDM Vol. 3C §27.6 to §27.8) and the VM-entry checks on them
//! (§29.2.1).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::vmx::caps::*;

verus! {

/// The VM-execution, VM-exit, and VM-entry control fields that VM-entry checks read.
pub struct VmcsControls {
    /// The pin-based VM-execution controls (Table 27-5).
    pub pin: u32,
    /// The primary processor-based VM-execution controls (Table 27-6).
    pub proc1: u32,
    /// The secondary processor-based VM-execution controls (Table 27-7).
    pub proc2: u32,
    /// The primary VM-exit controls (Table 27-14).
    pub exit: u32,
    /// The VM-entry controls (Table 27-17).
    pub entry: u32,
    pub cr3_target_count: u32,
    pub io_bitmap_a: u64,
    pub io_bitmap_b: u64,
    pub msr_bitmap: u64,
    pub vpid: u16,
    /// The EPT pointer (Table 27-9).
    pub eptp: u64,
    pub tsc_multiplier: u64,
    pub exit_msr_store_count: u32,
    pub exit_msr_load_count: u32,
    pub entry_msr_load_count: u32,
    /// The injected-event identification field (Table 27-18).
    pub event: u32,
    pub event_error_code: u32,
    pub entry_instruction_length: u32,
}

impl VmcsControls {
    /// "NMI exiting": pin-based bit 3.
    pub open spec fn nmi_exiting(self) -> bool {
        bit(self.pin as u64, 3)
    }

    /// "Virtual NMIs": pin-based bit 5.
    pub open spec fn virtual_nmis(self) -> bool {
        bit(self.pin as u64, 5)
    }

    /// "Activate VMX-preemption timer": pin-based bit 6.
    pub open spec fn preemption_timer(self) -> bool {
        bit(self.pin as u64, 6)
    }

    /// "NMI-window exiting": primary bit 22.
    pub open spec fn nmi_window_exiting(self) -> bool {
        bit(self.proc1 as u64, 22)
    }

    /// "Use I/O bitmaps": primary bit 25.
    pub open spec fn io_bitmaps(self) -> bool {
        bit(self.proc1 as u64, 25)
    }

    /// "Use MSR bitmaps": primary bit 28.
    pub open spec fn msr_bitmaps(self) -> bool {
        bit(self.proc1 as u64, 28)
    }

    /// "Activate secondary controls": primary bit 31.
    pub open spec fn secondary(self) -> bool {
        bit(self.proc1 as u64, 31)
    }

    /// The secondary controls in effect: all 0 unless "activate secondary controls" is 1
    /// (§27.6.2).
    pub open spec fn proc2_in_effect(self) -> u64 {
        if self.secondary() {
            self.proc2 as u64
        } else {
            0
        }
    }

    /// "Enable EPT": secondary bit 1.
    pub open spec fn ept(self) -> bool {
        bit(self.proc2_in_effect(), 1)
    }

    /// "Enable VPID": secondary bit 5.
    pub open spec fn vpid_enabled(self) -> bool {
        bit(self.proc2_in_effect(), 5)
    }

    /// "Unrestricted guest": secondary bit 7.
    pub open spec fn unrestricted_guest(self) -> bool {
        bit(self.proc2_in_effect(), 7)
    }

    /// "Use TSC scaling": secondary bit 25.
    pub open spec fn tsc_scaling(self) -> bool {
        bit(self.proc2_in_effect(), 25)
    }

    /// "Host address-space size": VM-exit bit 9.
    pub open spec fn host_64(self) -> bool {
        bit(self.exit as u64, 9)
    }

    /// "Load IA32_PAT": VM-exit bit 19.
    pub open spec fn exit_load_pat(self) -> bool {
        bit(self.exit as u64, 19)
    }

    /// "Load IA32_EFER": VM-exit bit 21.
    pub open spec fn exit_load_efer(self) -> bool {
        bit(self.exit as u64, 21)
    }

    /// "Save VMX-preemption timer value": VM-exit bit 22.
    pub open spec fn save_preemption_timer(self) -> bool {
        bit(self.exit as u64, 22)
    }

    /// "Load debug controls": VM-entry bit 2.
    pub open spec fn load_debug_controls(self) -> bool {
        bit(self.entry as u64, 2)
    }

    /// "IA-32e mode guest": VM-entry bit 9.
    pub open spec fn ia32e_guest(self) -> bool {
        bit(self.entry as u64, 9)
    }

    /// "Load IA32_PAT": VM-entry bit 14.
    pub open spec fn entry_load_pat(self) -> bool {
        bit(self.entry as u64, 14)
    }

    /// "Load IA32_EFER": VM-entry bit 15.
    pub open spec fn entry_load_efer(self) -> bool {
        bit(self.entry as u64, 15)
    }

    /// Whether an event is injected (bit 31 of the injected-event identification field) with
    /// event type `kind` (bits 10:8).
    pub open spec fn injects(self, kind: u64) -> bool {
        bit(self.event as u64, 31) && bits(self.event as u64, 10, 8) == kind
    }
}

/// The pin-based controls that the model covers: bits 6:0. "Process posted interrupts" (bit 7)
/// isn't modeled.
pub spec const PIN_MODELED: u64 = 0x7f;

/// The primary processor-based controls that the model covers: all but reserved bits 0 and 18,
/// "activate tertiary controls" (bit 17), and "use TPR shadow" (bit 21).
pub spec const PROC1_MODELED: u64 = 0xffd9_fffe;

/// The secondary processor-based controls that the model covers: "enable EPT", "descriptor-table
/// exiting", "enable RDTSCP", "enable VPID", "WBINVD exiting", "unrestricted guest", "PAUSE-loop
/// exiting", "RDRAND exiting", "enable INVPCID", "RDSEED exiting", "conceal VMX from PT",
/// "enable XSAVES/XRSTORS", "use TSC scaling", "enable user wait and pause", and "VMM bus-lock
/// detection" (bits 1-3, 5-7, 10-12, 16, 19, 20, 25, 26, 30).
pub spec const PROC2_MODELED: u64 = 0x4619_1cee;

/// The primary VM-exit controls that the model covers: all but "load IA32_PERF_GLOBAL_CTRL"
/// (bit 12), "load CET state" (bit 28), "load PKRS" (bit 29), "save IA32_PERF_GLOBAL_CTRL"
/// (bit 30), and "activate secondary controls" (bit 31).
pub spec const EXIT_MODELED: u64 = 0x0fff_efff;

/// The VM-entry controls that the model covers: the default1 bits 8:0 and 12, "IA-32e mode
/// guest" (bit 9), "load IA32_PAT" (bit 14), "load IA32_EFER" (bit 15), and "conceal VMX from
/// PT" (bit 17).
pub spec const ENTRY_MODELED: u64 = 0x2_d3ff;

/// Whether the controls are within the model: they set only modeled controls, enable EPT without
/// its accessed and dirty flags (EPTP bit 6) or supervisor shadow-stack control (EPTP bit 7),
/// which the EPT model doesn't cover, and use no MSR list for VMX transitions.
pub open spec fn controls_modeled(c: VmcsControls) -> bool {
    &&& c.pin as u64 & !PIN_MODELED == 0 && c.proc1 as u64 & !PROC1_MODELED == 0
    &&& c.proc2_in_effect() & !PROC2_MODELED == 0
    &&& c.exit as u64 & !EXIT_MODELED == 0 && c.entry as u64 & !ENTRY_MODELED == 0
    &&& c.ept() && !bit(c.eptp, 6) && !bit(c.eptp, 7)
    &&& c.exit_msr_store_count == 0 && c.exit_msr_load_count == 0 && c.entry_msr_load_count == 0
}

/// Whether the control vectors have allowed settings (§29.2.1.1, §29.2.1.2, §29.2.1.3). The
/// secondary controls are checked only if "activate secondary controls" is 1.
pub open spec fn controls_allowed(caps: VmxCaps, c: VmcsControls) -> bool {
    &&& allowed_settings(caps.pinbased, c.pin) && allowed_settings(caps.procbased, c.proc1)
    &&& c.secondary() ==> allowed_settings(caps.procbased2, c.proc2)
    &&& allowed_settings(caps.exit, c.exit) && allowed_settings(caps.entry, c.entry)
}

} // verus!
