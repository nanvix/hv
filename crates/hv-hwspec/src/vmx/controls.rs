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
    /// "External-interrupt exiting": pin-based bit 0.
    pub open spec fn external_interrupt_exiting(self) -> bool {
        bit(self.pin as u64, 0)
    }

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

    /// "Interrupt-window exiting": primary bit 2.
    pub open spec fn interrupt_window_exiting(self) -> bool {
        bit(self.proc1 as u64, 2)
    }

    /// "HLT exiting": primary bit 7.
    pub open spec fn hlt_exiting(self) -> bool {
        bit(self.proc1 as u64, 7)
    }

    /// "INVLPG exiting": primary bit 9.
    pub open spec fn invlpg_exiting(self) -> bool {
        bit(self.proc1 as u64, 9)
    }

    /// "MWAIT exiting": primary bit 10.
    pub open spec fn mwait_exiting(self) -> bool {
        bit(self.proc1 as u64, 10)
    }

    /// "RDPMC exiting": primary bit 11.
    pub open spec fn rdpmc_exiting(self) -> bool {
        bit(self.proc1 as u64, 11)
    }

    /// "RDTSC exiting": primary bit 12.
    pub open spec fn rdtsc_exiting(self) -> bool {
        bit(self.proc1 as u64, 12)
    }

    /// "CR3-load exiting": primary bit 15.
    pub open spec fn cr3_load_exiting(self) -> bool {
        bit(self.proc1 as u64, 15)
    }

    /// "CR3-store exiting": primary bit 16.
    pub open spec fn cr3_store_exiting(self) -> bool {
        bit(self.proc1 as u64, 16)
    }

    /// "CR8-load exiting": primary bit 19.
    pub open spec fn cr8_load_exiting(self) -> bool {
        bit(self.proc1 as u64, 19)
    }

    /// "CR8-store exiting": primary bit 20.
    pub open spec fn cr8_store_exiting(self) -> bool {
        bit(self.proc1 as u64, 20)
    }

    /// "NMI-window exiting": primary bit 22.
    pub open spec fn nmi_window_exiting(self) -> bool {
        bit(self.proc1 as u64, 22)
    }

    /// "MOV-DR exiting": primary bit 23.
    pub open spec fn mov_dr_exiting(self) -> bool {
        bit(self.proc1 as u64, 23)
    }

    /// "Unconditional I/O exiting": primary bit 24.
    pub open spec fn unconditional_io_exiting(self) -> bool {
        bit(self.proc1 as u64, 24)
    }

    /// "Use I/O bitmaps": primary bit 25.
    pub open spec fn io_bitmaps(self) -> bool {
        bit(self.proc1 as u64, 25)
    }

    /// "Use MSR bitmaps": primary bit 28.
    pub open spec fn msr_bitmaps(self) -> bool {
        bit(self.proc1 as u64, 28)
    }

    /// "MONITOR exiting": primary bit 29.
    pub open spec fn monitor_exiting(self) -> bool {
        bit(self.proc1 as u64, 29)
    }

    /// "PAUSE exiting": primary bit 30.
    pub open spec fn pause_exiting(self) -> bool {
        bit(self.proc1 as u64, 30)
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

    /// "Descriptor-table exiting": secondary bit 2.
    pub open spec fn descriptor_table_exiting(self) -> bool {
        bit(self.proc2_in_effect(), 2)
    }

    /// "Enable RDTSCP": secondary bit 3.
    pub open spec fn enable_rdtscp(self) -> bool {
        bit(self.proc2_in_effect(), 3)
    }

    /// "Enable VPID": secondary bit 5.
    pub open spec fn vpid_enabled(self) -> bool {
        bit(self.proc2_in_effect(), 5)
    }

    /// "WBINVD exiting": secondary bit 6.
    pub open spec fn wbinvd_exiting(self) -> bool {
        bit(self.proc2_in_effect(), 6)
    }

    /// "Unrestricted guest": secondary bit 7.
    pub open spec fn unrestricted_guest(self) -> bool {
        bit(self.proc2_in_effect(), 7)
    }

    /// "PAUSE-loop exiting": secondary bit 10.
    pub open spec fn pause_loop_exiting(self) -> bool {
        bit(self.proc2_in_effect(), 10)
    }

    /// "RDRAND exiting": secondary bit 11.
    pub open spec fn rdrand_exiting(self) -> bool {
        bit(self.proc2_in_effect(), 11)
    }

    /// "Enable INVPCID": secondary bit 12.
    pub open spec fn enable_invpcid(self) -> bool {
        bit(self.proc2_in_effect(), 12)
    }

    /// "Enable VM functions": secondary bit 13.
    pub open spec fn enable_vmfunc(self) -> bool {
        bit(self.proc2_in_effect(), 13)
    }

    /// "VMCS shadowing": secondary bit 14.
    pub open spec fn vmcs_shadowing(self) -> bool {
        bit(self.proc2_in_effect(), 14)
    }

    /// "Enable ENCLS exiting": secondary bit 15.
    pub open spec fn encls_exiting(self) -> bool {
        bit(self.proc2_in_effect(), 15)
    }

    /// "RDSEED exiting": secondary bit 16.
    pub open spec fn rdseed_exiting(self) -> bool {
        bit(self.proc2_in_effect(), 16)
    }

    /// "Enable XSAVES/XRSTORS": secondary bit 20.
    pub open spec fn enable_xsaves(self) -> bool {
        bit(self.proc2_in_effect(), 20)
    }

    /// "Use TSC scaling": secondary bit 25.
    pub open spec fn tsc_scaling(self) -> bool {
        bit(self.proc2_in_effect(), 25)
    }

    /// "Enable user wait and pause": secondary bit 26.
    pub open spec fn enable_user_wait_pause(self) -> bool {
        bit(self.proc2_in_effect(), 26)
    }

    /// "Enable PCONFIG": secondary bit 27.
    pub open spec fn enable_pconfig(self) -> bool {
        bit(self.proc2_in_effect(), 27)
    }

    /// "Save debug controls": VM-exit bit 2.
    pub open spec fn save_debug_controls(self) -> bool {
        bit(self.exit as u64, 2)
    }

    /// "Host address-space size": VM-exit bit 9.
    pub open spec fn host_64(self) -> bool {
        bit(self.exit as u64, 9)
    }

    /// "Acknowledge interrupt on exit": VM-exit bit 15.
    pub open spec fn acknowledge_interrupt_on_exit(self) -> bool {
        bit(self.exit as u64, 15)
    }

    /// "Save IA32_PAT": VM-exit bit 18.
    pub open spec fn save_pat(self) -> bool {
        bit(self.exit as u64, 18)
    }

    /// "Save IA32_EFER": VM-exit bit 20.
    pub open spec fn save_efer(self) -> bool {
        bit(self.exit as u64, 20)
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

    /// "Clear IA32_BNDCFGS": VM-exit bit 23.
    pub open spec fn clear_bndcfgs(self) -> bool {
        bit(self.exit as u64, 23)
    }

    /// "Clear IA32_RTIT_CTL": VM-exit bit 25.
    pub open spec fn clear_rtit_ctl(self) -> bool {
        bit(self.exit as u64, 25)
    }

    /// "Clear IA32_LBR_CTL": VM-exit bit 26.
    pub open spec fn clear_lbr_ctl(self) -> bool {
        bit(self.exit as u64, 26)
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
/// exiting", "RDRAND exiting", "enable INVPCID", "enable ENCLS exiting", "RDSEED exiting",
/// "conceal VMX from PT", "enable XSAVES/XRSTORS", "use TSC scaling", "enable user wait and
/// pause", and "VMM bus-lock detection" (bits 1-3, 5-7, 10-12, 15, 16, 19, 20, 25, 26, 30).
pub spec const PROC2_MODELED: u64 = 0x4619_9cee;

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

/// Whether `addr` is 4-KByte aligned and below MAXPHYADDR, as a bitmap address must be
/// (§29.2.1.1).
pub open spec fn page_addr_ok(caps: VmxCaps, addr: u64) -> bool {
    addr & 0xfff == 0 && phys_addr_ok(caps, addr)
}

/// Whether the EPT pointer passes the VM-entry checks (§29.2.1.1, Table 27-9, A.10): a memory
/// type and a page-walk length that the processor supports, accessed and dirty flags only if
/// supported, reserved bits 11:7 clear, and an address below MAXPHYADDR.
pub open spec fn eptp_ok(caps: VmxCaps, eptp: u64) -> bool {
    let memory_type = bits(eptp, 2, 0);
    let walk = bits(eptp, 5, 3);
    &&& (memory_type == 0 && bit(caps.ept_vpid_cap, 8)) || (memory_type == 6 && bit(
        caps.ept_vpid_cap,
        14,
    ))
    &&& (walk == 3 && bit(caps.ept_vpid_cap, 6)) || (walk == 4 && bit(caps.ept_vpid_cap, 7))
    &&& bit(eptp, 6) ==> bit(caps.ept_vpid_cap, 21)
    &&& eptp & mask(11, 7) == 0 && phys_addr_ok(caps, eptp & mask(63, 12))
}

/// Whether the VM-execution and VM-exit control fields pass the checks of §29.2.1.1 and
/// §29.2.1.2 that apply to the modeled controls. The CR3-target count is also kept within the
/// number that IA32_VMX_MISC[24:16] reports.
pub open spec fn execution_controls_ok(caps: VmxCaps, c: VmcsControls) -> bool {
    &&& c.cr3_target_count <= 4 && c.cr3_target_count as u64 <= bits(caps.misc, 24, 16)
    &&& c.io_bitmaps() ==> page_addr_ok(caps, c.io_bitmap_a) && page_addr_ok(caps, c.io_bitmap_b)
    &&& c.msr_bitmaps() ==> page_addr_ok(caps, c.msr_bitmap)
    &&& c.virtual_nmis() ==> c.nmi_exiting()
    &&& c.nmi_window_exiting() ==> c.virtual_nmis()
    &&& c.vpid_enabled() ==> c.vpid != 0
    &&& c.ept() ==> eptp_ok(caps, c.eptp)
    &&& c.unrestricted_guest() ==> c.ept()
    &&& c.tsc_scaling() ==> c.tsc_multiplier != 0
    &&& c.save_preemption_timer() ==> c.preemption_timer()
}

/// Whether a hardware exception with `vector` delivers an error code: #DF, #TS, #NP, #SS, #GP,
/// #PF, and #AC (vectors 8, 10 to 14, and 17).
pub open spec fn exception_has_error_code(vector: u64) -> bool {
    vector == 8 || (10 <= vector <= 14) || vector == 17
}

/// Whether the event-injection fields pass the checks of §29.2.1.3 (Table 27-18), for a guest
/// whose CR0 field is `guest_cr0`. With FRED transitions off, an "other event" can only be a
/// pending MTF VM exit, which needs the 1-setting of "monitor trap flag" (bit 59 of the primary
/// capability MSR).
pub open spec fn event_injection_ok(caps: VmxCaps, c: VmcsControls, guest_cr0: u64) -> bool {
    let e = c.event as u64;
    let kind = bits(e, 10, 8);
    let vector = bits(e, 7, 0);
    let error_code = bit(e, 11);
    let real_mode = c.unrestricted_guest() && !bit(guest_cr0, 0);
    bit(e, 31) ==> {
        &&& kind != 1 && (kind == 2 ==> vector == 2) && (kind == 3 ==> vector <= 31)
        &&& kind == 7 ==> vector == 0 && bit(caps.procbased, 59)
        &&& (kind != 3 || real_mode) ==> !error_code
        &&& (kind == 3 && !real_mode && !bit(caps.basic, 56)) ==> error_code
            == exception_has_error_code(vector)
        &&& bit(e, 13) ==> kind == 3 && bit(caps.basic, 58)
        &&& e & mask(30, 14) == 0 && !bit(e, 12)
        &&& error_code ==> c.event_error_code >> 16 == 0
        &&& 4 <= kind <= 6 ==> c.entry_instruction_length <= 15 && (c.entry_instruction_length != 0
            || bit(caps.misc, 30))
    }
}

/// Whether the control fields pass the checks of §29.2.1, for a guest whose CR0 field is
/// `guest_cr0`.
pub open spec fn controls_ok(caps: VmxCaps, c: VmcsControls, guest_cr0: u64) -> bool {
    &&& controls_allowed(caps, c)
    &&& execution_controls_ok(caps, c)
    &&& event_injection_ok(caps, c, guest_cr0)
}

} // verus!
