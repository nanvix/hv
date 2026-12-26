// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The SYSCALL MSRs and KERNEL_GS_BASE that a VP writes itself: VMX's transitions switch none of
//! them, so hv reads them back with RDMSR after each run, while under SVM VMSAVE puts them in the
//! VP's VMCB, from which hv copies them, SFMASK's bits 31:0 alone, which VMSAVE keeps (#1958).
//! Either way, GetVpRegisters reads back what the VP wrote, and so does the VP after its next
//! entry. That second read-back checks hv's WRMSRs of the five before an entry under VMX, but not
//! hv's copy into the VMCB under SVM, since VMSAVE left the VP's own values there: the world case's
//! `msrs_and_xstate`, whose VP reads the values that SetVpRegisters gave it, checks that copy.
//! hv writes LSTAR, CSTAR, and only the other MSRs whose root and VP values differ, so the root
//! holds the VP's values as the VP writes its own: hv's entry writes none of the five under VMX but
//! LSTAR and CSTAR, and its exit still gives the root its own back.
//! Under SVM, a VP may also set STAR's bits 31:0, which AMD's processors take as legacy mode's
//! SYSCALL target: DispatchVp still runs it, and SetVpRegisters sets the STAR that it read back.
//! Intel 64 processors reserve them, and the VP's WRMSR raises #GP there, but under KVM's nested
//! VMX, which takes them.

use hv_abi::hypercall::Status;
use hv_abi::register::RegisterName;

use super::{GP_BYTE, PORT, RUN, XSTATE_IP, real_mode};
use crate::child::{dispatch, register, set_register};
use crate::harness::Harness;
use crate::{catch, x86};

/// The MSRs that the VP writes, with the values that it writes: their index, their name, and the
/// value, other than what SetVpRegisters gave it, in the order that `XSTATE_CODE` reads them. STAR
/// keeps bits 31:0 clear, and SFMASK sets its bit 31.
const OWN: [(u32, RegisterName, u64); 5] = [
    (0xc000_0081, RegisterName::STAR, 0x0013_0008_0000_0000),
    (0xc000_0082, RegisterName::LSTAR, 0x0000_7fff_0000_5000),
    (0xc000_0083, RegisterName::CSTAR, 0x0000_7fff_0000_6000),
    (0xc000_0084, RegisterName::SFMASK, 0x8004_0700),
    (
        0xc000_0102,
        RegisterName::KERNEL_GS_BASE,
        0x0000_7fff_0000_7000,
    ),
];
/// The code at F000:F800: each of [`OWN`] written with `mov ecx, index; mov eax, low; mov edx,
/// high; wrmsr`, then `out E9h, al`, and `jmp near F200h`, to the code that reads them back
/// (`XSTATE_CODE`).
const OWN_IP: u64 = 0xf800;
const OWN_SIZE: usize = 20 * OWN.len() + 5;
pub(super) const OWN_CODE: (usize, [u8; OWN_SIZE]) = (0x800, own_code());
/// What [`OWN_CODE`]'s write to port E9h gives: EAX, as the last WRMSR left it. The #GP handler's,
/// after a WRMSR that faulted, gives `GP_BYTE` in AL instead.
const OWN_WRITTEN: u64 = OWN[OWN.len() - 1].2 & 0xffff_ffff;
/// The STAR that the VP writes, with bits 31:0 set, and the code at F000:F900: `mov ecx,
/// C0000081h; mov eax, 00030004h; mov edx, 00010002h; wrmsr`, then `out E9h, al` twice, and
/// `jmp $`.
const STAR_LOW: u64 = 0x0001_0002_0003_0004;
const STAR_IP: u64 = 0xf900;
pub(super) const STAR_CODE: (usize, [u8; 26]) = (
    0x900,
    [
        0x66, 0xb9, 0x81, 0x00, 0x00, 0xc0, 0x66, 0xb8, 0x04, 0x00, 0x03, 0x00, 0x66, 0xba, 0x02,
        0x00, 0x01, 0x00, 0x0f, 0x30, 0xe6, 0xe9, 0xe6, 0xe9, 0xeb, 0xfe,
    ],
);

/// [`OWN_CODE`]'s bytes.
const fn own_code() -> [u8; OWN_SIZE] {
    let mut code = [0; OWN_SIZE];
    let mut k = 0;
    while k < OWN.len() {
        let i = OWN[k].0.to_le_bytes();
        let low = (OWN[k].2 as u32).to_le_bytes();
        let high = ((OWN[k].2 >> 32) as u32).to_le_bytes();
        // mov ecx, index; mov eax, low; mov edx, high; wrmsr
        let write = [
            0x66, 0xb9, i[0], i[1], i[2], i[3], 0x66, 0xb8, low[0], low[1], low[2], low[3], 0x66,
            0xba, high[0], high[1], high[2], high[3], 0x0f, 0x30,
        ];
        let mut j = 0;
        while j < write.len() {
            code[k * write.len() + j] = write[j];
            j += 1;
        }
        k += 1;
    }
    let jump = (XSTATE_IP as u16)
        .wrapping_sub(OWN_IP as u16 + OWN_SIZE as u16)
        .to_le_bytes();
    // out e9h, al; jmp near F200h
    let tail = [0xe6, 0xe9, 0xe9, jump[0], jump[1]];
    let mut j = 0;
    while j < tail.len() {
        code[20 * OWN.len() + j] = tail[j];
        j += 1;
    }
    code
}

pub(super) fn run(h: &mut Harness, child: u64) {
    own(h, child);
    star(h, child);
}

/// The VP writes [`OWN`] itself: GetVpRegisters reads the values back, SFMASK's included, and so
/// does the VP after its next entry. The root holds the VP's values as the VP writes its own, so
/// that hv's entry writes none of them but LSTAR and CSTAR (hv-vp's `switch::msrs::enter` skips
/// the others whose values are the same): hv's exit must still read the VP's, and give the root its
/// own back.
fn own(h: &mut Harness, child: u64) {
    let vp: [Result<u64, Status>; OWN.len()] = core::array::from_fn(|k| register(child, OWN[k].1));
    let saved: [Result<u64, _>; OWN.len()] = core::array::from_fn(|k| catch::rdmsr(OWN[k].0));
    // SAFETY: the root's values of these MSRs only matter to SYSCALL and SWAPGS, which the payload
    // doesn't use.
    let held = vp.iter().all(Result::is_ok)
        && unsafe {
            OWN.iter()
                .zip(vp)
                .try_for_each(|(&(index, ..), value)| catch::wrmsr(index, value.unwrap_or(0)))
        }
        .is_ok();
    let reset = real_mode(child, OWN_IP);
    let wrote = held && reset && RUN.written(PORT, dispatch(child, 0)) == Some(OWN_WRITTEN);
    let root: [Result<u64, _>; OWN.len()] = core::array::from_fn(|k| catch::rdmsr(OWN[k].0));
    for (&(index, ..), value) in OWN.iter().zip(saved) {
        if let Ok(value) = value {
            // SAFETY: as above, putting back the root's own values.
            let _ = unsafe { catch::wrmsr(index, value) };
        }
    }
    let what = "the root gets back its SYSCALL MSRs and KERNEL_GS_BASE, which were the VP's as the \
                VP wrote its own";
    let root = root.map(Result::ok);
    if wrote && root == vp.map(Result::ok) {
        h.check(what, true);
    } else {
        h.check(
            format_args!("{what} (held {held}, wrote {wrote}, VP's {vp:x?}, root's {root:x?})"),
            false,
        );
    }
    let read: [Result<u64, Status>; OWN.len()] =
        core::array::from_fn(|k| register(child, OWN[k].1));
    let what = "GetVpRegisters reads back the SYSCALL MSRs and KERNEL_GS_BASE that the VP wrote, \
                SFMASK included";
    if wrote && read == OWN.map(|(_, _, value)| Ok(value)) {
        h.check(what, true);
    } else {
        h.check(
            format_args!("{what} (set {reset}, wrote {wrote}, read {read:x?})"),
            false,
        );
    }
    // A VP whose WRMSR faulted spins in the #GP handler, and no exit would end its next run.
    let seen: [Option<u64>; 2 * OWN.len()] = if wrote {
        core::array::from_fn(|_| RUN.written(PORT, dispatch(child, 0)))
    } else {
        [None; 2 * OWN.len()]
    };
    let want: [Option<u64>; 2 * OWN.len()] =
        core::array::from_fn(|k| Some((OWN[k / 2].2 >> (32 * (k % 2))) & 0xffff_ffff));
    let what = "the VP reads back its own SYSCALL MSRs and KERNEL_GS_BASE after its next entry";
    if wrote && seen == want {
        h.check(what, true);
    } else {
        h.check(format_args!("{what} (read {seen:x?})"), false);
    }
}

/// A VP that sets STAR's bits 31:0 itself. Under SVM, AMD's processors take them, so the VP runs
/// again, GetVpRegisters reads its STAR back, and SetVpRegisters sets that STAR again, as a VMM
/// that restores the VP would. Intel 64 processors reserve them, so under VMX the VP's WRMSR
/// raises #GP, and its STAR stays as it was. KVM's nested VMX takes them instead, so there the
/// check is skipped, and SetVpRegisters gives the VP back its STAR, which hv's entries would
/// refuse.
fn star(h: &mut Harness, child: u64) {
    let before = register(child, RegisterName::STAR);
    let reset = real_mode(child, STAR_IP);
    let wrote = if reset {
        RUN.written(PORT, dispatch(child, 0))
    } else {
        None
    };
    if !x86::vmmcall() {
        let what =
            "a VP's WRMSR of STAR's bits 31:0, which Intel 64 processors reserve, raises #GP";
        let after = register(child, RegisterName::STAR);
        let took = wrote == Some(STAR_LOW & 0xffff_ffff) && after == Ok(STAR_LOW);
        if wrote.map(|w| w & 0xff) == Some(GP_BYTE) && before.is_ok() && after == before {
            h.check(what, true);
        } else if took
            && before.is_ok_and(|b| set_register(child, RegisterName::STAR, b) == Status::SUCCESS)
        {
            h.skip(what, "the CPU took the bits, as KVM's nested VMX does");
        } else {
            h.check(
                format_args!(
                    "{what} (set {reset}, wrote {wrote:x?}, read {before:x?}, then {after:x?})"
                ),
                false,
            );
        }
        return;
    }
    let what = "a VP that sets STAR's bits 31:0 itself runs again";
    let wrote = wrote == Some(STAR_LOW & 0xffff_ffff);
    let read = register(child, RegisterName::STAR);
    // As in `own`, the next run follows only a write that didn't fault.
    let again = (wrote && read == Ok(STAR_LOW)).then(|| dispatch(child, 0));
    let ran = again.is_some_and(|again| RUN.written(PORT, again).is_some());
    let restored = set_register(child, RegisterName::STAR, STAR_LOW) == Status::SUCCESS;
    if ran && restored {
        h.check(what, true);
    } else {
        h.check(
            format_args!(
                "{what} (set {reset}, wrote {wrote}, read {read:x?}, then {again:?}, restored \
                 {restored})"
            ),
            false,
        );
    }
}
