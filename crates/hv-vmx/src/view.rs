// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How the VMCS encodes hv-virt's view of a control block (`hv_virt::guest::spec::Guest`): segment
//! attributes, activity states, event injection, the blocking of events, and the exits that hv
//! turns on or off. Each encoder ensures that decoding its result (`spec`) gives back what it
//! encoded, so the VMX control block's setters change its view exactly.

use hv_hwspec::vmx::controls::VmcsControls;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::guest::Activity;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Controls `c` with the "IA-32e mode guest" VM-entry control as the guest's EFER.LMA says
/// (`spec::in_mode`).
pub fn in_mode(c: &VmcsControls, efer: u64) -> (r: VmcsControls)
    ensures
        r == spec::in_mode(*c, efer),
{
    VmcsControls {
        pin: c.pin,
        proc1: c.proc1,
        proc2: c.proc2,
        exit: c.exit,
        entry: if efer & 0x400 != 0 {
            c.entry | 0x200
        } else {
            c.entry & !0x200
        },
        cr3_target_count: c.cr3_target_count,
        io_bitmap_a: c.io_bitmap_a,
        io_bitmap_b: c.io_bitmap_b,
        msr_bitmap: c.msr_bitmap,
        vpid: c.vpid,
        eptp: c.eptp,
        tsc_multiplier: c.tsc_multiplier,
        exit_msr_store_count: c.exit_msr_store_count,
        exit_msr_load_count: c.exit_msr_load_count,
        entry_msr_load_count: c.entry_msr_load_count,
        event: c.event,
        event_error_code: c.event_error_code,
        entry_instruction_length: c.entry_instruction_length,
    }
}

/// The access rights of a segment with attributes `a`: unusable if it isn't present.
pub fn access_rights(a: u64) -> (ar: u32)
    requires
        a <= 0xffff,
    ensures
        spec::attributes(ar) == a,
{
    let a = a as u32;
    if a & 0x80 == 0 {
        assert((a | 0x1_0000) & 0x1_0000 != 0 && (a | 0x1_0000) & 0xff7f == a) by (bit_vector)
            requires
                a <= 0xffff && a & 0x80 == 0,
        ;
        a | 0x1_0000
    } else {
        assert(a & 0x1_0000 == 0 && a & 0xffff == a) by (bit_vector)
            requires
                a <= 0xffff,
        ;
        a
    }
}

/// The attributes of a segment with access rights `ar` (`spec::attributes`).
pub fn attributes(ar: u32) -> (a: u64)
    ensures
        a == spec::attributes(ar),
        a <= 0xffff,
{
    assert(ar & 0xff7f <= 0xffff && ar & 0xffff <= 0xffff) by (bit_vector);
    if ar & 0x1_0000 != 0 {
        (ar & 0xff7f) as u64
    } else {
        (ar & 0xffff) as u64
    }
}

/// The activity of activity state `state` (`spec::activity`).
pub fn activity(state: u32) -> (a: Activity)
    ensures
        a == spec::activity(state),
{
    match state {
        0 => Activity::Active,
        1 => Activity::Halted,
        3 => Activity::WaitForSipi,
        _ => Activity::Shutdown,
    }
}

/// The activity state of activity `a`.
pub fn activity_state(a: Activity) -> (state: u32)
    ensures
        spec::activity(state) == a,
        state <= 3,
{
    match a {
        Activity::Active => 0,
        Activity::Halted => 1,
        Activity::Shutdown => 2,
        Activity::WaitForSipi => 3,
    }
}

/// The VM-entry interruption information, exception error code, and instruction length that
/// inject `i`: an NMI with vector 2, and a software exception as a privileged one (type 5) for
/// INT1 and as type 6 for INT3 and INTO.
pub fn injection_fields(i: Option<Injection>) -> (f: (u32, u32, u32))
    ensures
        spec::injection(f.0, f.1, f.2) == i,
{
    match i {
        None => {
            assert(0u32 & 0x8000_0000 == 0) by (bit_vector);
            (0, 0, 0)
        },
        Some(Injection::Interrupt { vector }) => {
            let v = vector as u32;
            assert((0x8000_0000 | v) & 0x8000_0000 != 0 && ((0x8000_0000 | v) >> 8) & 7 == 0 && (
            0x8000_0000 | v) & 0xff == v) by (bit_vector)
                requires
                    v <= 0xff,
            ;
            (0x8000_0000 | v, 0, 0)
        },
        Some(Injection::Nmi) => {
            assert(0x8000_0202u32 & 0x8000_0000 != 0 && (0x8000_0202u32 >> 8) & 7 == 2)
                by (bit_vector);
            (0x8000_0202, 0, 0)
        },
        Some(Injection::Exception { vector, error_code: Some(code) }) => {
            let v = vector as u32;
            assert((0x8000_0b00 | v) & 0x8000_0000 != 0 && ((0x8000_0b00 | v) >> 8) & 7 == 3 && (
            0x8000_0b00 | v) & 0xff == v && (0x8000_0b00 | v) & 0x800 != 0) by (bit_vector)
                requires
                    v <= 0xff,
            ;
            (0x8000_0b00 | v, code, 0)
        },
        Some(Injection::Exception { vector, error_code: None }) => {
            let v = vector as u32;
            assert((0x8000_0300 | v) & 0x8000_0000 != 0 && ((0x8000_0300 | v) >> 8) & 7 == 3 && (
            0x8000_0300 | v) & 0xff == v && (0x8000_0300 | v) & 0x800 == 0) by (bit_vector)
                requires
                    v <= 0xff,
            ;
            (0x8000_0300 | v, 0, 0)
        },
        Some(Injection::Software { vector, insn_len, exception }) => {
            let v = vector as u32;
            let kind: u32 = if !exception {
                4
            } else if vector == 1 {
                5
            } else {
                6
            };
            assert((0x8000_0000 | kind << 8 | v) & 0x8000_0000 != 0 && ((0x8000_0000 | kind << 8
                | v) >> 8) & 7 == kind && (0x8000_0000 | kind << 8 | v) & 0xff == v) by (bit_vector)
                requires
                    v <= 0xff,
                    4 <= kind <= 6,
            ;
            (0x8000_0000 | kind << 8 | v, 0, insn_len as u32)
        },
    }
}

/// The injection that the VM-entry interruption information `event`, exception error code
/// `error_code`, and instruction length `length` describe (`spec::injection`).
pub fn injection(event: u32, error_code: u32, length: u32) -> (i: Option<Injection>)
    ensures
        i == spec::injection(event, error_code, length),
{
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

/// The interruptibility state `intr` with hv-virt's shadow `shadow` and NMI blocking
/// `nmi_blocked`. A shadow keeps the kind of blocking that `intr` has; a new one is blocking by
/// STI where RFLAGS.IF (`interrupts`) allows it (§29.3.1.5), and by MOV SS otherwise.
pub fn blocking(intr: u32, interrupts: bool, shadow: bool, nmi_blocked: bool) -> (r: u32)
    ensures
        spec::shadow(r) == shadow,
        spec::nmi_blocked(r) == nmi_blocked,
{
    assert(intr & 3 <= 3) by (bit_vector);
    let kind: u32 = if !shadow {
        0
    } else if intr & 3 != 0 {
        intr & 3
    } else if interrupts {
        1
    } else {
        2
    };
    let nmi: u32 = if nmi_blocked {
        8
    } else {
        0
    };
    assert((((intr & !0xb) | kind | nmi) & 3 != 0) == (kind != 0) && (((intr & !0xb) | kind | nmi)
        & 8 != 0) == (nmi != 0)) by (bit_vector)
        requires
            kind <= 3,
            nmi == 0 || nmi == 8,
    ;
    (intr & !0xb) | kind | nmi
}

/// The pin-based, primary, and secondary processor-based controls `pin`, `proc1`, and `proc2`
/// with the exits in `x` turned on and the others off (`spec::intercepts`). NMI exiting comes with
/// virtual NMIs (pin-based bit 5), which need it; the window exits stay as they were.
pub fn intercept_controls(pin: u32, proc1: u32, proc2: u32, x: Intercepts) -> (r: (u32, u32, u32))
    ensures
        spec::intercepts(r.0, r.1, r.2, x.exceptions) == x,
        spec::interrupt_window(r.1) == spec::interrupt_window(proc1),
        spec::nmi_window(r.1) == spec::nmi_window(proc1),
{
    let e: u32 = if x.external_interrupt {
        1
    } else {
        0
    };
    let n: u32 = if x.nmi {
        0x28
    } else {
        0
    };
    let h: u32 = if x.hlt {
        0x80
    } else {
        0
    };
    let m: u32 = if x.mwait {
        0x400
    } else {
        0
    };
    let mo: u32 = if x.monitor {
        0x2000_0000
    } else {
        0
    };
    let p: u32 = if x.pause {
        0x4000_0000
    } else {
        0
    };
    let w: u32 = if x.wbinvd {
        0x40
    } else {
        0
    };
    let r: u32 = if x.rdpmc {
        0x800
    } else {
        0
    };
    let c8: u32 = if x.cr8 {
        0x18_0000
    } else {
        0
    };
    let pin_new = (pin & !0x29) | e | n;
    let proc1_new = (proc1 & !0x6018_0c80) | h | m | r | c8 | mo | p;
    let proc2_new = (proc2 & !0x40) | w;
    assert((pin_new & 1 != 0) == (e != 0) && (pin_new & 8 != 0) == (n != 0)) by (bit_vector)
        requires
            pin_new == (pin & !0x29) | e | n,
            e == 0 || e == 1,
            n == 0 || n == 0x28,
    ;
    assert({
        &&& (proc1_new & 0x80 != 0) == (h != 0)
        &&& (proc1_new & 0x400 != 0) == (m != 0)
        &&& (proc1_new & 0x800 != 0) == (r != 0)
        &&& (proc1_new & 0x18_0000 == 0x18_0000) == (c8 != 0)
        &&& (proc1_new & 0x2000_0000 != 0) == (mo != 0)
        &&& (proc1_new & 0x4000_0000 != 0) == (p != 0)
        &&& proc1_new & 4 == proc1 & 4 && proc1_new & 0x40_0000 == proc1 & 0x40_0000
    }) by (bit_vector)
        requires
            proc1_new == (proc1 & !0x6018_0c80) | h | m | r | c8 | mo | p,
            h == 0 || h == 0x80,
            m == 0 || m == 0x400,
            r == 0 || r == 0x800,
            c8 == 0 || c8 == 0x18_0000,
            mo == 0 || mo == 0x2000_0000,
            p == 0 || p == 0x4000_0000,
    ;
    assert((proc2_new & 0x40 != 0) == (w != 0)) by (bit_vector)
        requires
            proc2_new == (proc2 & !0x40) | w,
            w == 0 || w == 0x40,
    ;
    (pin_new, proc1_new, proc2_new)
}

/// The primary processor-based controls `proc1` with interrupt-window and NMI-window exiting as
/// `interrupt_window` and `nmi_window` say, and the other controls as they were.
pub fn window_controls(proc1: u32, interrupt_window: bool, nmi_window: bool) -> (r: u32)
    ensures
        spec::interrupt_window(r) == interrupt_window,
        spec::nmi_window(r) == nmi_window,
        spec::intercepts(0, r, 0, 0) == spec::intercepts(0, proc1, 0, 0),
{
    let i: u32 = if interrupt_window {
        4
    } else {
        0
    };
    let n: u32 = if nmi_window {
        0x40_0000
    } else {
        0
    };
    let r = (proc1 & !0x40_0004) | i | n;
    assert({
        &&& (r & 4 != 0) == (i != 0) && (r & 0x40_0000 != 0) == (n != 0)
        &&& r & 0x80 == proc1 & 0x80 && r & 0x400 == proc1 & 0x400 && r & 0x800 == proc1 & 0x800
        &&& r & 0x18_0000 == proc1 & 0x18_0000
        &&& r & 0x2000_0000 == proc1 & 0x2000_0000 && r & 0x4000_0000 == proc1 & 0x4000_0000
    }) by (bit_vector)
        requires
            r == (proc1 & !0x40_0004) | i | n,
            i == 0 || i == 4,
            n == 0 || n == 0x40_0000,
    ;
    r
}

} // verus!
