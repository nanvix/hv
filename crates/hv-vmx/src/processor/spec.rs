// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the VM-entry checks make of a guest's view (`Processor::accepts`): the guest state that a
//! view stands for (`guest`), checked with the controls that the guest-state checks read of a
//! canonical block (`controls`). And what they make of the controls that a block enters with,
//! with no injection (`Processor::controls_ok`): the checks on those controls without the windows
//! and the IA-32e mode control (`plain`), and on the processor's host state (`controls_pass`).

use hv_hwspec::vmx::caps::VmxCaps;
use hv_hwspec::vmx::controls::{VmcsControls, controls_modeled, controls_ok};
use hv_hwspec::vmx::guest::{Segment as Descriptor, VmcsGuest, guest_modeled, guest_state_ok};
use hv_hwspec::vmx::host::{VmcsHost, host_state_ok};
use hv_virt::guest::spec::GuestState;
use hv_virt::guest::{Activity, Reg, Segment};
use vstd::prelude::*;

verus! {

/// Controls `c` without what `Processor::controls_ok` sets aside: the injection and the windows,
/// which the guest's blocking decides, and the IA-32e mode control, which its EFER does.
pub open spec fn plain(c: VmcsControls) -> VmcsControls {
    VmcsControls {
        proc1: c.proc1 & !0x40_0004,
        entry: c.entry & !0x200,
        event: 0,
        event_error_code: 0,
        entry_instruction_length: 0,
        ..c
    }
}

/// The checks on controls `c`, as a block with no injection enters with them, and on host state
/// `h`, on a processor with capabilities `caps` (`Processor::controls_ok`).
pub open spec fn controls_pass(caps: VmxCaps, c: VmcsControls, h: VmcsHost) -> bool {
    controls_modeled(c) && controls_ok(caps, c, 0) && host_state_ok(caps, c, h)
}

/// The access rights that `view::access_rights` makes of attributes `a`: unusable if the segment
/// isn't present.
pub open spec fn access_rights(a: u64) -> u32 {
    if a & 0x80 == 0 {
        (a as u32) | 0x1_0000
    } else {
        a as u32
    }
}

/// The activity state of activity `a` (`view::activity_state`).
pub open spec fn activity_state(a: Activity) -> u32 {
    match a {
        Activity::Active => 0,
        Activity::Halted => 1,
        Activity::Shutdown => 2,
        Activity::WaitForSipi => 3,
    }
}

/// Segment register `seg` of view `s`.
pub open spec fn descriptor(s: GuestState, seg: Segment) -> Descriptor {
    Descriptor {
        selector: (s.reg)(Reg::Selector(seg)) as u16,
        base: (s.reg)(Reg::Base(seg)),
        limit: (s.reg)(Reg::Limit(seg)) as u32,
        access_rights: access_rights((s.reg)(Reg::Attributes(seg))),
    }
}

/// The interruptibility state of view `s`: its shadow as blocking by MOV SS, which the checks
/// accept wherever they accept a canonical block's blocking by STI, and blocking by NMI.
pub open spec fn interruptibility(s: GuestState) -> u32 {
    (if s.shadow {
        2u32
    } else {
        0
    }) | (if s.nmi_blocked {
        8u32
    } else {
        0
    })
}

/// The guest state that view `s` stands for, with nothing beyond it: no shadow VMCS linked, no
/// pending debug exception but the view's, and no PDPTE, which the checks read only under PAE
/// paging.
pub open spec fn guest(s: GuestState) -> VmcsGuest {
    let pd = (s.reg)(Reg::PendingDebug);
    VmcsGuest {
        cr0: (s.reg)(Reg::Cr0),
        cr3: (s.reg)(Reg::Cr3),
        cr4: (s.reg)(Reg::Cr4),
        dr7: (s.reg)(Reg::Dr7),
        rip: (s.reg)(Reg::Rip),
        rflags: (s.reg)(Reg::Rflags),
        es: descriptor(s, Segment::Es),
        cs: descriptor(s, Segment::Cs),
        ss: descriptor(s, Segment::Ss),
        ds: descriptor(s, Segment::Ds),
        fs: descriptor(s, Segment::Fs),
        gs: descriptor(s, Segment::Gs),
        ldtr: descriptor(s, Segment::Ldtr),
        tr: descriptor(s, Segment::Tr),
        gdtr_base: (s.reg)(Reg::GdtrBase),
        gdtr_limit: (s.reg)(Reg::GdtrLimit) as u32,
        idtr_base: (s.reg)(Reg::IdtrBase),
        idtr_limit: (s.reg)(Reg::IdtrLimit) as u32,
        debugctl: (s.reg)(Reg::DebugCtl),
        sysenter_esp: (s.reg)(Reg::SysenterEsp),
        sysenter_eip: (s.reg)(Reg::SysenterEip),
        pat: (s.reg)(Reg::Pat),
        efer: (s.reg)(Reg::Efer),
        activity: activity_state(s.activity),
        interruptibility: interruptibility(s),
        pending_debug: (pd & 0xf) | (pd >> 4 & 1) << 14,
        link_pointer: u64::MAX,
        pdpte0: 0,
        pdpte1: 0,
        pdpte2: 0,
        pdpte3: 0,
    }
}

/// The controls that the guest-state checks read of a canonical block with no injection
/// (`block::spec::canonical_controls`): unrestricted guest; loading the debug controls, IA32_PAT,
/// and IA32_EFER; and IA-32e mode as the guest's EFER.LMA says (`view::spec::in_mode`).
pub open spec fn controls(s: GuestState) -> VmcsControls {
    VmcsControls {
        pin: 0,
        proc1: 0x8000_0000,
        proc2: 0x80,
        exit: 0,
        entry: if (s.reg)(Reg::Efer) & 0x400 != 0 {
            0xc204
        } else {
            0xc004
        },
        cr3_target_count: 0,
        io_bitmap_a: 0,
        io_bitmap_b: 0,
        msr_bitmap: 0,
        vpid: 0,
        eptp: 0,
        tsc_multiplier: 0,
        exit_msr_store_count: 0,
        exit_msr_load_count: 0,
        entry_msr_load_count: 0,
        event: 0,
        event_error_code: 0,
        entry_instruction_length: 0,
    }
}

/// The VM-entry checks on the guest state accept view `s` on a processor with capabilities
/// `caps` (`Processor::accepts`).
pub open spec fn accepts(caps: VmxCaps, s: GuestState) -> bool {
    guest_modeled(guest(s)) && guest_state_ok(caps, controls(s), guest(s))
}

} // verus!
