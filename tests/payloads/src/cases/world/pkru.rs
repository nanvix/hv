// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! PKRU, which hv switches only through XSAVE, as state component 9 (docs/abi.md, "Policy", and
//! docs/architecture/partitions-and-world-switch.md, "State-switch obligations"). Where the CPUs
//! have protection keys, the child gets a second VP, VP 1, whose CPUID table reports them with
//! XSAVE's PKRU component, once SetVpCpuid has refused them without it. VP 0's table enables no
//! PKRU component, and each VP sets CR4.PKE itself, as a child may whatever its table says. The
//! case checks that:
//! - no VP reads the root's PKRU or another VP's: VP 1's starts at 0, and VP 0 reads 0 at each
//!   entry, since XRSTOR initializes PKRU for a VP whose area doesn't hold it;
//! - VP 1 keeps the PKRU that it writes across dispatches, while VP 0 runs in between, with its
//!   XCR0[9] set and with it clear: the switch saves the components that the VP's table enables,
//!   whatever its XCR0;
//! - the root gets its own PKRU back after each dispatch;
//! - the VP calls reach VP 1's PKRU through its XSAVE state, since no register name holds it:
//!   GetVpState gives the PKRU that VP 1 wrote, in component 9, and SetVpState sets the one that
//!   VP 1 reads at its next entry.

use core::arch::asm;
use core::fmt::Debug;

use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::message::{IoPortIntercept, MessageType};
use hv_abi::policy::CpuidEntry;
use hv_abi::register::RegisterName;
use hv_abi::run_page::{ControlPage, RegisterPage};
use hv_abi::vp::{DispatchOutcome, StateType};

use super::{
    PORT, VP1_CONTROL, VP1_REGISTERS, XSAVE_STATE, dispatch, fast, frame, page, real_mode, status,
    written,
};
use crate::harness::Harness;
use crate::{catch, hypercall, x86};

/// CPUID.(07H,0):ECX's PKU, and CR4's PKE and OSXSAVE.
const PKU: u32 = 1 << 3;
const CR4_PKE: u32 = 1 << 22;
const CR4_OSXSAVE: u32 = 1 << 18;
/// VP 1's XSAVE components, x87, SSE, and PKRU, and the XCR0s that it runs with: all three, and
/// then x87 alone.
const COMPONENTS: u32 = 0x203;
const XCR0_SET: u32 = COMPONENTS;
const XCR0_CLEAR: u32 = 1;
/// The root's PKRU while the case runs, the one that Linux gives its processes, which disables
/// access through every key but key 0. PKRU governs only user pages, which the payload has none
/// of.
const ROOT: u32 = 0x5555_5554;
/// The PKRUs that VP 1 writes with XCR0[9] set and then clear, the one that SetVpState gives it,
/// and the one that VP 0 writes.
const SET: u32 = 0x1234_5678;
const CLEAR: u32 = 0x0abc_def0;
const STATE: u32 = 0x3c3c_3c3c;
const OTHER: u32 = 0x0f0f_0f00;

/// The checks of `setup` and `run`, which skip without protection keys.
const REFUSED: &str =
    "SetVpCpuid refuses a table that reports protection keys without XSAVE's PKRU component";
const CREATED: &str =
    "CreateVp creates VP 1, and SetVpCpuid gives it protection keys and XSAVE's PKRU component";
const ISOLATED: &str = "no VP reads the root's PKRU or another VP's: VP 1's starts at 0, and VP 0, \
                        whose table enables no PKRU component, reads 0 at each entry";
const KEPT_SET: &str =
    "VP 1 keeps its PKRU across dispatches with XCR0[9] set, while VP 0 runs between them";
const KEPT_CLEAR: &str =
    "VP 1 keeps its PKRU across dispatches with XCR0[9] clear, while VP 0 runs between them";
const ROOT_BACK: &str = "the root gets its own PKRU back after each dispatch";
const GOT: &str = "GetVpState's XSAVE state holds VP 1's PKRU, in component 9";
const GIVEN: &str = "SetVpState sets the PKRU that VP 1 reads at its next entry";
const NO_KEYS: &str = "the CPUs don't have protection keys";

/// `xor ecx, ecx; rdpkru; out E9h, eax`: the VP writes its PKRU to port E9h.
const READ: [u8; 9] = [0x66, 0x31, 0xc9, 0x0f, 0x01, 0xee, 0x66, 0xe7, 0xe9];
/// VP 1's code at F000:FA00: CR4.PKE and CR4.OSXSAVE on, XCR0 [`XCR0_SET`], its PKRU to port E9h,
/// [`SET`] into PKRU and to port E9h, its PKRU to port E9h, XCR0 [`XCR0_CLEAR`], [`CLEAR`] into
/// PKRU and to port E9h, its PKRU to port E9h twice, and `jmp $`.
const VP1_IP: u64 = 0xfa00;
pub(super) const VP1_CODE: (usize, [u8; 116]) = (
    0xa00,
    concat(&[
        &cr4(CR4_PKE | CR4_OSXSAVE),
        &xcr0(XCR0_SET),
        &READ,
        &write(SET),
        &READ,
        &xcr0(XCR0_CLEAR),
        &write(CLEAR),
        &READ,
        &READ,
        &[0xeb, 0xfe],
    ]),
);
/// VP 0's code at F000:FB00: CR4.PKE on, then, in a loop, its PKRU to port E9h, and [`OTHER`] into
/// PKRU and to port E9h.
const VP0_IP: u64 = 0xfb00;
pub(super) const VP0_CODE: (usize, [u8; 41]) = (
    0xb00,
    concat(&[&cr4(CR4_PKE), &READ, &write(OTHER), &[0xeb, 0xe3]]),
);

/// VP 1's CPUID entries, as (leaf, subleaf, EAX, EBX, ECX, EDX), each for its subleaf alone, as hv
/// requires of both leaves: leaf 0Dh's subleaf 0 with VP 1's XSAVE components, and leaf 7's
/// subleaf 0 with protection keys alone.
const LEAF_D: [u32; 6] = [0xd, 0, COMPONENTS, 0, 0, 0];
const LEAF_7: [u32; 6] = [7, 0, 0, 0, PKU, 0];

/// Where VP 1's XSAVE state holds XSTATE_BV and XCOMP_BV, in its header, and PKRU, its only
/// component past SSE's, right after the header, at a multiple of 64 bytes whatever the
/// component's alignment. XCOMP_BV gives VP 1's components, in the compacted format (bit 63).
const XSTATE_BV: usize = 512;
const XCOMP_BV: usize = 520;
const PKRU_AT: usize = 576;
const COMPACTED: u64 = 1 << 63 | COMPONENTS as u64;

/// What a dispatch shows.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shows {
    /// A VP's PKRU is neither the root's nor another VP's.
    Isolated,
    /// VP 1 keeps its PKRU with this XCR0, which GetVpRegisters reads.
    Kept(u32),
    /// VP 1 reads the PKRU that SetVpState gave it.
    Given,
}

/// The dispatches, in order: the VP, the doubleword that it writes to port E9h, and what that
/// shows. SetVpState gives VP 1 [`STATE`] before the last.
const STEPS: [(u32, u32, Shows); 10] = [
    (1, 0, Shows::Isolated),
    (1, SET, Shows::Kept(XCR0_SET)),
    (0, 0, Shows::Isolated),
    (0, OTHER, Shows::Isolated),
    (1, SET, Shows::Kept(XCR0_SET)),
    (1, CLEAR, Shows::Kept(XCR0_CLEAR)),
    (0, 0, Shows::Isolated),
    (0, OTHER, Shows::Isolated),
    (1, CLEAR, Shows::Kept(XCR0_CLEAR)),
    (1, STATE, Shows::Given),
];

/// What the case's setup made of VP 1.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Vp1 {
    /// The CPUs don't have protection keys, so there's no VP 1.
    Absent,
    /// CreateVp failed.
    Missing,
    /// VP 1 exists, with protection keys and XSAVE's PKRU component in its CPUID table if `true`.
    Created(bool),
}

/// Where the CPUs have protection keys, creates VP 1 of `child`, a child in setup, with its run
/// page, and gives its CPUID table protection keys and XSAVE's PKRU component, once SetVpCpuid has
/// refused protection keys alone.
pub(super) fn setup(h: &mut Harness, child: u64) -> Vp1 {
    if x86::cpuid(0, 0).eax < 7 || x86::cpuid(7, 0).ecx & PKU == 0 {
        h.skip(REFUSED, NO_KEYS);
        h.skip(CREATED, NO_KEYS);
        return Vp1::Absent;
    }
    let input = [child, 1, frame(VP1_CONTROL), frame(VP1_REGISTERS)];
    // SAFETY: CreateVp makes the run page's frames VP 1's, which the case only reads and writes as
    // hv's run page.
    let made = status(unsafe { hypercall::paged(Control::simple(CallCode::CREATE_VP), input) });
    if made != Status::SUCCESS {
        report(h, CREATED, false, made);
        return Vp1::Missing;
    }
    let alone = set_cpuid(child, &[LEAF_7]);
    report(
        h,
        REFUSED,
        alone == Status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR,
        alone,
    );
    let set = set_cpuid(child, &[LEAF_D, LEAF_7]);
    report(h, CREATED, set == Status::SUCCESS, set);
    Vp1::Created(set == Status::SUCCESS)
}

/// The dispatches of [`STEPS`], with the root's PKRU [`ROOT`] around them, and their checks.
pub(super) fn run(h: &mut Harness, child: u64, vp1: Vp1) {
    let checks = [ISOLATED, KEPT_SET, KEPT_CLEAR, ROOT_BACK, GOT, GIVEN];
    match vp1 {
        Vp1::Absent => {
            for what in checks {
                h.skip(what, NO_KEYS);
            }
            return;
        }
        // Setup's checks failed.
        Vp1::Missing | Vp1::Created(false) => return,
        Vp1::Created(true) => {}
    }
    let cr4 = x86::cr4();
    // SAFETY: the CPU has protection keys, and PKRU governs only user pages, which the payload has
    // none of.
    if unsafe { catch::write_cr4(cr4 | u64::from(CR4_PKE)) }.is_err() {
        for what in checks {
            report(h, what, false, "the root can't set CR4.PKE");
        }
        return;
    }
    // SAFETY: CR4.PKE is set.
    let saved = unsafe { rdpkru() };
    // SAFETY: as above.
    unsafe { wrpkru(ROOT) };
    let reset = real_mode(child, VP0_IP);
    vp1_rip(VP1_IP);
    let mut seen = [None; STEPS.len()];
    let mut ok = [false; STEPS.len()];
    let (mut own, mut held, mut given) = (true, None, None);
    for (k, &(vp, want, shows)) in STEPS.iter().enumerate() {
        // Each dispatch follows only one that went as expected, and VP 0's only once it's back in
        // real mode: a VP that took an exception spins in its handler, and no exit would end its
        // next run.
        if (vp == 0 && !reset) || (k > 0 && !ok[k - 1]) {
            break;
        }
        if shows == Shows::Given {
            let state = get_state(child);
            held = Some(state.map(|size| {
                let pkru = read(PKRU_AT) as u32;
                (size, read(XSTATE_BV), read(XCOMP_BV), pkru)
            }));
            given = state.ok().map(|_| give(child, STATE));
        }
        seen[k] = if vp == 0 {
            written(dispatch(child))
        } else {
            vp1_dispatch(child)
        };
        // SAFETY: CR4.PKE is set.
        own &= unsafe { rdpkru() } == ROOT;
        let xcr0 = match shows {
            Shows::Kept(xcr0) => vp1_xcr0(child) == Ok(u64::from(xcr0)),
            _ => true,
        };
        ok[k] = seen[k] == Some(u64::from(want)) && xcr0;
    }
    // SAFETY: as above, putting back the root's own PKRU and CR4.
    unsafe {
        wrpkru(saved);
        let _ = catch::write_cr4(cr4);
    }
    let shown = |what: Shows| STEPS.iter().zip(ok).all(|(step, ok)| step.2 != what || ok);
    report(h, ISOLATED, shown(Shows::Isolated), seen);
    report(h, KEPT_SET, shown(Shows::Kept(XCR0_SET)), seen);
    report(h, KEPT_CLEAR, shown(Shows::Kept(XCR0_CLEAR)), seen);
    h.check(ROOT_BACK, own);
    let size = PKRU_AT as u64 + u64::from(x86::cpuid(0xd, 9).eax);
    let holds = held.is_some_and(|held| {
        held.is_ok_and(|(n, bv, comp, pkru)| {
            n == size && bv & 1 << 9 != 0 && comp == COMPACTED && pkru == CLEAR
        })
    });
    report(h, GOT, holds, held);
    let last = seen[STEPS.len() - 1];
    report(
        h,
        GIVEN,
        given == Some(Status::SUCCESS) && shown(Shows::Given),
        (given, last),
    );
}

/// Deletes VP 1, if the case created it.
pub(super) fn teardown(h: &mut Harness, child: u64, vp1: Vp1) {
    if let Vp1::Created(_) = vp1 {
        let deleted = status(fast(CallCode::DELETE_VP, child, 1));
        h.check("DeleteVp deletes VP 1", deleted == Status::SUCCESS);
    }
}

/// Reports check `what`, which passed if `ok`, with `detail` if it failed.
fn report(h: &mut Harness, what: &str, ok: bool, detail: impl Debug) {
    if ok {
        h.check(what, true);
    } else {
        h.check(format_args!("{what} ({detail:x?})"), false);
    }
}

/// SetVpCpuid of `entries`, each for its subleaf alone, for VP 1 of `child`.
fn set_cpuid(child: u64, entries: &[[u32; 6]]) -> Status {
    let pair = |low: u32, high: u32| u64::from(low) | u64::from(high) << 32;
    let header = [child, pair(1, entries.len() as u32)];
    let words = entries.iter().flat_map(|&[leaf, subleaf, a, b, c, d]| {
        [
            pair(leaf, subleaf),
            pair(CpuidEntry::SUBLEAF_SIGNIFICANT, a),
            pair(b, c),
            pair(d, 0),
        ]
    });
    let control = Control::simple(CallCode::SET_VP_CPUID);
    // SAFETY: SetVpCpuid writes none of the root's memory.
    status(unsafe { hypercall::paged(control, header.into_iter().chain(words)) })
}

/// DispatchVp of VP 1 of `child`: the doubleword that it wrote to port E9h, if the run ended there,
/// as `written` gives VP 0's; the VMM then completes the write, moving RIP past it.
fn vp1_dispatch(child: u64) -> Option<u64> {
    let exited = fast(CallCode::DISPATCH_VP, child, 1).is_ok_and(|regs| {
        regs.result.status() == Status::SUCCESS
            && DispatchOutcome(regs.rdx) == DispatchOutcome::EXIT
    });
    // SAFETY: the page is VP 1's control page, which hv writes only while a dispatch runs.
    let message = unsafe { page(VP1_CONTROL).cast::<ControlPage>().read_volatile() }.message;
    // SAFETY: the payload holds at least an IoPortIntercept, which is plain data.
    let io = unsafe {
        message
            .payload
            .as_ptr()
            .cast::<IoPortIntercept>()
            .read_unaligned()
    };
    let wrote =
        exited && message.header.kind == MessageType::X64_IO_PORT_INTERCEPT && io.port == PORT;
    if wrote {
        vp1_rip(io.header.rip + u64::from(io.header.instruction_length_and_cr8 & 0xf));
    }
    wrote.then_some(io.rax & 0xffff_ffff)
}

/// Sets VP 1's RIP through its register page, as `set_rip` sets VP 0's.
fn vp1_rip(rip: u64) {
    let registers = page(VP1_REGISTERS).cast::<RegisterPage>();
    // SAFETY: the page is VP 1's register page, which hv rewrote when its last dispatch ended, if
    // it ran, and no dispatch runs now.
    unsafe {
        (&raw mut (*registers).rip).write_volatile(rip);
        let dirty = (&raw const (*registers).dirty).read_volatile();
        (&raw mut (*registers).dirty)
            .write_volatile(dirty | RegisterPage::DIRTY_INSTRUCTION_POINTER);
    }
}

/// VP 1's XCR0, from GetVpRegisters, or the call's status.
fn vp1_xcr0(child: u64) -> Result<u64, Status> {
    let input = [child, 1 | 1 << 32, u64::from(RegisterName::XFEM.0)];
    // SAFETY: GetVpRegisters writes only the output page.
    match status(unsafe { hypercall::paged(Control::simple(CallCode::GET_VP_REGISTERS), input) }) {
        Status::SUCCESS => Ok(hypercall::output(0)),
        status => Err(status),
    }
}

/// GetVpState of VP 1's XSAVE state into [`XSAVE_STATE`]: the state's size, or the call's status.
fn get_state(child: u64) -> Result<u64, Status> {
    let input = [child, state_header(), 1, frame(XSAVE_STATE)];
    // SAFETY: GetVpState writes only the output page and the state's page, which the case reads
    // once the call returns.
    match status(unsafe { hypercall::paged(Control::simple(CallCode::GET_VP_STATE), input) }) {
        Status::SUCCESS => Ok(hypercall::output(0)),
        status => Err(status),
    }
}

/// Puts `pkru` in the XSAVE state that [`XSAVE_STATE`] holds, as its PKRU component, and gives VP
/// 1 that state with SetVpState: the call's status.
fn give(child: u64, pkru: u32) -> Status {
    let bv = read(XSTATE_BV) | 1 << 9;
    let state = page(XSAVE_STATE);
    // SAFETY: the page is the case's, and no call uses it now.
    unsafe {
        state.add(XSTATE_BV).cast::<u64>().write_volatile(bv);
        state.add(PKRU_AT).cast::<u32>().write_volatile(pkru);
    }
    let input = [child, state_header(), 1, frame(XSAVE_STATE)];
    // SAFETY: SetVpState only reads the state's page.
    status(unsafe { hypercall::paged(Control::simple(CallCode::SET_VP_STATE), input) })
}

/// The word of GetVpState's and SetVpState's input that names VP 1 and its XSAVE state.
fn state_header() -> u64 {
    1 | u64::from(StateType::XSAVE.0) << 32
}

/// The quadword at byte `at` of [`XSAVE_STATE`], a multiple of 8.
fn read(at: usize) -> u64 {
    // SAFETY: the page is the case's, and no call writes it now.
    unsafe { page(XSAVE_STATE).add(at).cast::<u64>().read_volatile() }
}

/// The root's PKRU.
///
/// # Safety
///
/// CR4.PKE is set.
unsafe fn rdpkru() -> u32 {
    let pkru: u32;
    // SAFETY: as the caller guarantees. The bytes are RDPKRU, which reads PKRU into EAX, with ECX
    // 0, and clears EDX.
    unsafe {
        asm!(
            ".byte 0x0f, 0x01, 0xee",
            in("ecx") 0u32,
            out("eax") pkru,
            out("edx") _,
            options(nomem, nostack, preserves_flags),
        );
    }
    pkru
}

/// Sets the root's PKRU to `value`.
///
/// # Safety
///
/// CR4.PKE is set. PKRU governs only user pages, which the payload has none of.
unsafe fn wrpkru(value: u32) {
    // SAFETY: as the caller guarantees. The bytes are WRPKRU, which writes EAX into PKRU, with ECX
    // and EDX 0.
    unsafe {
        asm!(
            ".byte 0x0f, 0x01, 0xef",
            in("eax") value,
            in("ecx") 0u32,
            in("edx") 0u32,
            options(nostack, preserves_flags),
        );
    }
}

/// `mov eax, cr4; or eax, bits; mov cr4, eax`.
const fn cr4(bits: u32) -> [u8; 12] {
    let b = bits.to_le_bytes();
    [
        0x0f, 0x20, 0xe0, 0x66, 0x0d, b[0], b[1], b[2], b[3], 0x0f, 0x22, 0xe0,
    ]
}

/// `xor ecx, ecx; xor edx, edx; mov eax, value; xsetbv`: XCR0 `value`.
const fn xcr0(value: u32) -> [u8; 15] {
    let v = value.to_le_bytes();
    [
        0x66, 0x31, 0xc9, 0x66, 0x31, 0xd2, 0x66, 0xb8, v[0], v[1], v[2], v[3], 0x0f, 0x01, 0xd1,
    ]
}

/// `mov eax, value; xor ecx, ecx; xor edx, edx; wrpkru; out E9h, eax`: `value` into PKRU, and to
/// port E9h.
const fn write(value: u32) -> [u8; 18] {
    let v = value.to_le_bytes();
    [
        0x66, 0xb8, v[0], v[1], v[2], v[3], 0x66, 0x31, 0xc9, 0x66, 0x31, 0xd2, 0x0f, 0x01, 0xef,
        0x66, 0xe7, 0xe9,
    ]
}

/// The bytes of `parts`, in order, which fill exactly `N`.
const fn concat<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
    let mut code = [0; N];
    let (mut i, mut n) = (0, 0);
    while i < parts.len() {
        let mut j = 0;
        while j < parts[i].len() {
            code[n] = parts[i][j];
            n += 1;
            j += 1;
        }
        i += 1;
    }
    assert!(n == N);
    code
}
