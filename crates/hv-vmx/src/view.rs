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

<<<<<<< HEAD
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

||||||| merged common ancestors
/// The access rights of a segment with attributes `a`: unusable if it isn't present.
=======
>>>>>>> origin/main
/// The access rights of a segment with attributes `a`: unusable if it isn't present, and with no
/// bit above the unusable bit.
pub fn access_rights(a: u64) -> (ar: u32)
    requires
        a <= 0xffff,
    ensures
        spec::attributes(ar) == a,
        ar < 0x2_0000,
<<<<<<< HEAD
||||||| merged common ancestors
=======
        (ar & 0x1_0000 != 0) == (ar & 0x80 == 0),
>>>>>>> origin/main
{
    let a = a as u32;
    if a & 0x80 == 0 {
        assert((a | 0x1_0000) & 0x1_0000 != 0 && (a | 0x1_0000) & 0xff7f == a && (a | 0x1_0000)
<<<<<<< HEAD
            < 0x2_0000) by (bit_vector)
||||||| merged common ancestors
        assert((a | 0x1_0000) & 0x1_0000 != 0 && (a | 0x1_0000) & 0xff7f == a) by (bit_vector)
=======
            < 0x2_0000 && (a | 0x1_0000) & 0x80 == 0) by (bit_vector)
>>>>>>> origin/main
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
        i is None ==> f.0 & 0x8000_0000 == 0,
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
/// `nmi_blocked`. A shadow by MOV SS stays one; any other shadow is by STI where RFLAGS.IF
/// (`interrupts`) allows it (§29.3.1.5), and by MOV SS otherwise, which blocks at least as much.
/// The kind is then a function of the shadow, IF, and the kind that the processor last saved.
/// The other bits stay as they were.
pub fn blocking(intr: u32, interrupts: bool, shadow: bool, nmi_blocked: bool) -> (r: u32)
    ensures
        spec::shadow(r) == shadow,
        spec::nmi_blocked(r) == nmi_blocked,
        r & !0xb == intr & !0xb,
        shadow && !interrupts ==> r & 1 == 0,
<<<<<<< HEAD
||||||| merged common ancestors
=======
        r & 1 != 0 ==> interrupts,
        r & 3 != 3,
>>>>>>> origin/main
{
    let kind: u32 = if !shadow {
        0
    } else if intr & 2 == 0 && interrupts {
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
        & 8 != 0) == (nmi != 0) && ((intr & !0xb) | kind | nmi) & !0xb == intr & !0xb && (kind != 1
<<<<<<< HEAD
        ==> ((intr & !0xb) | kind | nmi) & 1 == 0)) by (bit_vector)
||||||| merged common ancestors
        & 8 != 0) == (nmi != 0)) by (bit_vector)
=======
        ==> ((intr & !0xb) | kind | nmi) & 1 == 0) && ((intr & !0xb) | kind | nmi) & 3 != 3)
        by (bit_vector)
>>>>>>> origin/main
        requires
            kind <= 2,
            nmi == 0 || nmi == 8,
    ;
    (intr & !0xb) | kind | nmi
}

/// The pin-based, primary, and secondary processor-based controls `pin`, `proc1`, and `proc2`
/// with the exits in `x` turned on and the others off (`spec::intercepts`). NMI exiting comes with
/// virtual NMIs (pin-based bit 5), which need it; the window exits stay as they were, and so do
/// "activate secondary controls" (primary bit 31) and "unrestricted guest" (secondary bit 7).
pub fn intercept_controls(pin: u32, proc1: u32, proc2: u32, x: Intercepts) -> (r: (u32, u32, u32))
    ensures
        spec::intercepts(r.0, r.1, r.2, x.exceptions) == x,
        spec::interrupt_window(r.1) == spec::interrupt_window(proc1),
        spec::nmi_window(r.1) == spec::nmi_window(proc1),
        r.1 & 0x8000_0000 == proc1 & 0x8000_0000 && r.2 & 0x80 == proc2 & 0x80,
<<<<<<< HEAD
||||||| merged common ancestors
=======
        (r.0 & 0x20 != 0) == (r.0 & 8 != 0),
>>>>>>> origin/main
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
    assert((pin_new & 1 != 0) == (e != 0) && (pin_new & 8 != 0) == (n != 0) && (pin_new & 0x20 != 0)
        == (pin_new & 8 != 0)) by (bit_vector)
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
        &&& proc1_new & 0x8000_0000 == proc1 & 0x8000_0000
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
    assert((proc2_new & 0x40 != 0) == (w != 0) && proc2_new & 0x80 == proc2 & 0x80) by (bit_vector)
        requires
            proc2_new == (proc2 & !0x40) | w,
            w == 0 || w == 0x40,
    ;
    (pin_new, proc1_new, proc2_new)
}

/// The ABI's pending debug exceptions in pending-debug-exceptions field `pending`
/// (`spec::pending_debug`).
pub fn pending_debug(pending: u64) -> (v: u64)
    ensures
        v == spec::pending_debug(pending),
        v < 0x20,
{
    assert((pending & 0xf) | (pending >> 14 & 1) << 4 < 0x20) by (bit_vector);
    (pending & 0xf) | (pending >> 14 & 1) << 4
}

/// The breakpoints that DR7 value `dr7` enables (`spec::enabled_breakpoints`).
pub fn enabled_breakpoints(dr7: u64) -> (m: u64)
    ensures
        m == spec::enabled_breakpoints(dr7),
{
    let b0: u64 = if dr7 & 3 != 0 {
        1
    } else {
        0
    };
    let b1: u64 = if dr7 & 0xc != 0 {
        2
    } else {
        0
    };
    let b2: u64 = if dr7 & 0x30 != 0 {
        4
    } else {
        0
    };
    let b3: u64 = if dr7 & 0xc0 != 0 {
        8
    } else {
        0
    };
    b0 | b1 | b2 | b3
}

/// The pending-debug-exceptions field for the ABI's pending debug exceptions `v`, which fit it,
/// under DR7 value `dr7`: B0 to B3, BS for SingleStep, and the enabled-breakpoint bit (12) iff
/// DR7 enables one of the breakpoints, which VM entry needs to deliver them (§27.7.3).
pub fn pending_field(v: u64, dr7: u64) -> (pending: u64)
    requires
        v < 0x20,
    ensures
        spec::pending_debug(pending) == v,
        pending & !0x400f == 0 || pending & !0x400f == 0x1000,
        pending & 0x1000 == 0 ==> pending & !0x400f == 0,
        pending & 0x1000 != 0 <==> v & spec::enabled_breakpoints(dr7) != 0,
{
    let b: u64 = if v & enabled_breakpoints(dr7) != 0 {
        0x1000
    } else {
        0
    };
    let pending = (v & 0xf) | (v >> 4 & 1) << 14 | b;
    assert({
        &&& ((pending & 0xf) | (pending >> 14 & 1) << 4) == v
        &&& pending & !0x400f == b
        &&& (pending & 0x1000 != 0) == (b != 0)
    }) by (bit_vector)
        requires
            v < 0x20,
            b == 0 || b == 0x1000,
            pending == (v & 0xf) | (v >> 4 & 1) << 14 | b,
    ;
    pending
}

/// Pending-debug-exceptions field `pending` under a new DR7 value `dr7`: its enabled-breakpoint
/// bit (12) set iff DR7 enables one of its breakpoints, or kept with a pending RTM debug
/// exception (bit 16), which needs it (§29.3.1.5). The rest stays.
pub fn breakpoints_under(pending: u64, dr7: u64) -> (r: u64)
    ensures
        spec::pending_debug(r) == spec::pending_debug(pending),
        r & !0x1000 == pending & !0x1000,
        pending & !0x400f == 0 && r & 0x1000 == 0 ==> r & !0x400f == 0,
{
    if pending & enabled_breakpoints(dr7) != 0 || pending & 0x1_0000 != 0 {
        assert({
            &&& ((pending | 0x1000) & 0xf) | ((pending | 0x1000) >> 14 & 1) << 4 == (pending & 0xf)
                | (pending >> 14 & 1) << 4
            &&& (pending | 0x1000) & !0x1000 == pending & !0x1000 && (pending | 0x1000) & 0x1000
                != 0
        }) by (bit_vector);
        pending | 0x1000
    } else {
        assert({
            &&& ((pending & !0x1000) & 0xf) | ((pending & !0x1000) >> 14 & 1) << 4 == (pending
                & 0xf) | (pending >> 14 & 1) << 4
            &&& (pending & !0x1000) & !0x1000 == pending & !0x1000
            &&& pending & !0x400f == 0 ==> (pending & !0x1000) & !0x400f == 0
        }) by (bit_vector);
        pending & !0x1000
    }
}

/// The primary processor-based controls `proc1` with interrupt-window and NMI-window exiting as
/// `interrupt_window` and `nmi_window` say, and the other controls as they were.
pub fn window_controls(proc1: u32, interrupt_window: bool, nmi_window: bool) -> (r: u32)
    ensures
        spec::interrupt_window(r) == interrupt_window,
        spec::nmi_window(r) == nmi_window,
        spec::intercepts(0, r, 0, 0) == spec::intercepts(0, proc1, 0, 0),
        r & 0x8000_0000 == proc1 & 0x8000_0000,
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
        &&& r & 0x8000_0000 == proc1 & 0x8000_0000
    }) by (bit_vector)
        requires
            r == (proc1 & !0x40_0004) | i | n,
            i == 0 || i == 4,
            n == 0 || n == 0x40_0000,
    ;
    r
}

} // verus!
