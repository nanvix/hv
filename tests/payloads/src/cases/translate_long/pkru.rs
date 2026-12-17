// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! TranslateGva's protection keys: in 4-level paging with CR4.PKE set, PKRU governs the data
//! accesses to user pages, and hv's walk reads a VP's PKRU from its XSAVE state, as component 9
//! (docs/abi.md, "Translation and events"). Where the CPUs have protection keys, the case gives
//! VP 0's CPUID table protection keys and XSAVE's PKRU component, sets CR4.PKE and an SS of DPL 3
//! with SetVpRegisters, so that the walk's accesses are user-mode ones, and checks that, through
//! user entries to a 2 MB page whose PDE carries protection key [`KEY`]:
//! - with the PKRU that SetVpState gives the VP disabling access through the key, a read is a
//!   privilege violation;
//! - once SetVpState gives it a PKRU that allows the key, the same read translates to the page's
//!   guest-physical page.

use core::fmt::Debug;

use hv_abi::event::{TranslateFlags, TranslateResult};
use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::policy::CpuidEntry;
use hv_abi::register::RegisterName;
use hv_abi::vp::StateType;

use super::{
    CLEAR_PAGE, LARGE_PAGE, LONG_CR4, OFFSET, P, PD, PD_PAGE, PDPT, PDPT_PAGE, PML4, PS, RW,
    XSAVE_STATE, frame, page, set_registers, status, translate, write_entry,
};
use crate::harness::Harness;
use crate::{hypercall, x86};

/// CPUID.(07H,0):ECX's PKU, and CR4.PKE.
const PKU: u32 = 1 << 3;
const CR4_PKE: u64 = 1 << 22;
/// The VP's XSAVE components: x87, SSE, and PKRU.
const COMPONENTS: u32 = 0x203;
/// The VP's CPUID entries, as (leaf, subleaf, EAX, EBX, ECX, EDX), each for its subleaf alone:
/// leaf 0Dh's subleaf 0 with the VP's XSAVE components, and leaf 7's with protection keys alone.
const LEAF_D: [u32; 6] = [0xd, 0, COMPONENTS, 0, 0, 0];
const LEAF_7: [u32; 6] = [7, 0, 0, 0, PKU, 0];
/// A flat 4 GB data segment of DPL 3 (selector 2Bh), which makes the walk's accesses user-mode
/// ones.
const USER_SS: u64 = 0xffff_ffff | 0x2b << 32 | 0xc0f3 << 48;

/// The user flag of a paging-structure entry, and the protection key that the PDE carries, in its
/// bits 62:59.
const US: u64 = 1 << 2;
const KEY: u64 = 5;
/// The 2 MB page at 4040_0000h, right above the case's other one, and the guest-virtual page of
/// it that the walk reads, through PML4E 2, PDPTE 1, and PDE 1, which all set the user flag.
const KEYED_PAGE: u64 = LARGE_PAGE + 0x200;
const USER_PAGE: u64 = 2 << 27 | 1 << 18 | 1 << 9 | OFFSET;
/// PKRU with access disabled through every key but key 0, as Linux gives its processes, and the
/// same with key [`KEY`]'s access-disable and write-disable bits clear.
const DENIES: u32 = 0x5555_5554;
const ALLOWS: u32 = DENIES & !(3 << (2 * KEY));

/// Where the VP's XSAVE state holds XSTATE_BV, in its header, and PKRU, its only component past
/// SSE's, right after the header.
const XSTATE_BV: usize = 512;
const PKRU_AT: usize = 576;

const KEYED: &str = "SetVpCpuid gives VP 0 protection keys and XSAVE's PKRU component, and \
                     SetVpRegisters sets CR4.PKE and an SS of DPL 3";
const USER_MODE: &str = "with SS at DPL 3, a read of the supervisor page the walks translated is a \
                         privilege violation, so the reads below are user-mode";
const DENIED: &str = "with the VP's PKRU disabling access through a user page's protection key, a \
                      user-mode read of the page is a privilege violation";
const ALLOWED: &str =
    "once the VP's PKRU allows the key, the same read translates to its guest-physical page";
const NO_KEYS: &str = "the CPUs don't have protection keys";

/// Writes the user entries to the keyed 2 MB page, which no other walk goes through.
pub(super) fn write_entries() {
    write_entry(PML4, 2, PDPT_PAGE << 12 | P | RW | US);
    write_entry(PDPT, 1, PD_PAGE << 12 | P | RW | US);
    write_entry(PD, 1, KEYED_PAGE << 12 | P | RW | US | PS | KEY << 59);
}

/// Where the CPUs have protection keys, gives VP 0 of `child`, a VP in 4-level paging that never
/// runs, protection keys and user mode, and checks its walks under each PKRU.
pub(super) fn run(h: &mut Harness, child: u64) {
    if x86::cpuid(0, 0).eax < 7 || x86::cpuid(7, 0).ecx & PKU == 0 {
        for what in [KEYED, USER_MODE, DENIED, ALLOWED] {
            h.skip(what, NO_KEYS);
        }
        return;
    }
    let cpuid = set_cpuid(child, &[LEAF_D, LEAF_7]);
    let registers = set_registers(
        child,
        &[
            (RegisterName::CR4, LONG_CR4 | CR4_PKE, 0),
            (RegisterName::SS, 0, USER_SS),
        ],
    );
    let keyed = cpuid == Status::SUCCESS && registers == Status::SUCCESS;
    report(h, KEYED, keyed, (cpuid, registers));
    if !keyed {
        return;
    }
    let read = TranslateFlags::VALIDATE_READ;
    let supervisor = translate(child, CLEAR_PAGE, read);
    let rejected =
        supervisor.is_ok_and(|(result, _)| result == TranslateResult::PRIVILEGE_VIOLATION);
    report(h, USER_MODE, rejected, supervisor);
    let denied = give(child, DENIES).map(|_| translate(child, USER_PAGE, read));
    let violation = denied.is_ok_and(|walk| {
        walk.is_ok_and(|(result, _)| result == TranslateResult::PRIVILEGE_VIOLATION)
    });
    report(h, DENIED, violation, denied);
    let allowed = give(child, ALLOWS).map(|_| translate(child, USER_PAGE, read));
    let mapped = allowed == Ok(Ok((TranslateResult::SUCCESS, KEYED_PAGE | OFFSET)));
    report(h, ALLOWED, mapped, allowed);
}

/// Reports check `what`, which passed if `ok`, with `detail` if it failed.
fn report(h: &mut Harness, what: &str, ok: bool, detail: impl Debug) {
    if ok {
        h.check(what, true);
    } else {
        h.check(format_args!("{what} ({detail:x?})"), false);
    }
}

/// SetVpCpuid of `entries`, each for its subleaf alone, for VP 0 of `child`.
fn set_cpuid(child: u64, entries: &[[u32; 6]]) -> Status {
    let pair = |low: u32, high: u32| u64::from(low) | u64::from(high) << 32;
    let header = [child, pair(0, entries.len() as u32)];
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

/// Gives VP 0 of `child` PKRU `pkru`: gets its XSAVE state into [`XSAVE_STATE`] with GetVpState,
/// puts `pkru` in it as its PKRU component, and sets it with SetVpState. Fails with the name and
/// status of the call that failed.
fn give(child: u64, pkru: u32) -> Result<(), (&'static str, Status)> {
    let input = [child, state_header(), 1, frame(XSAVE_STATE)];
    // SAFETY: GetVpState writes only the output page and the state's page, which no other call
    // uses now.
    let got = status(unsafe { hypercall::paged(Control::simple(CallCode::GET_VP_STATE), input) });
    if got != Status::SUCCESS {
        return Err(("GetVpState", got));
    }
    let state = page(XSAVE_STATE);
    // SAFETY: the page is the case's, and no call uses it now; both offsets are within it, and
    // XSTATE_BV's is a multiple of 8.
    unsafe {
        let bv = state.add(XSTATE_BV).cast::<u64>();
        bv.write_volatile(bv.read_volatile() | 1 << 9);
        state.add(PKRU_AT).cast::<u32>().write_volatile(pkru);
    }
    // SAFETY: SetVpState only reads the state's page.
    match status(unsafe { hypercall::paged(Control::simple(CallCode::SET_VP_STATE), input) }) {
        Status::SUCCESS => Ok(()),
        status => Err(("SetVpState", status)),
    }
}

/// The word of GetVpState's and SetVpState's input that names VP 0 and its XSAVE state.
fn state_header() -> u64 {
    u64::from(StateType::XSAVE.0) << 32
}
