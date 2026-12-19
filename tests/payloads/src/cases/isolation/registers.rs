// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Invalid VP state (docs/abi.md, `SET_VP_REGISTERS`): SetVpRegisters refuses a value that is
//! invalid on its own, with a reserved bit set or a feature that the VP's CPUID table doesn't
//! report, with INVALID_REGISTER_VALUE, and then sets none of the call's registers. hv-spec's
//! `abi::registers` gives the rules. A new VP's CPUID table is empty: it reports no feature, and
//! gives a MAXPHYADDR of 36 bits and a linear-address width of 48.

use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::register::RegisterName;

use crate::child::status;
use crate::harness::Harness;
use crate::{hypercall, x86};

/// A present code segment's attributes (type 0Bh, S, and P), with reserved bit 8 set too.
const CS_RESERVED: u128 = 0x019b;

/// Values that SetVpRegisters refuses for a new VP, each with what makes it invalid.
const INVALID: [(&str, RegisterName, u128); 20] = [
    ("RFLAGS with reserved bit 1 clear", RegisterName::RFLAGS, 0),
    (
        "RFLAGS with reserved bit 15 set",
        RegisterName::RFLAGS,
        0x8002,
    ),
    ("CR0 with PG but not PE", RegisterName::CR0, 0x8000_0010),
    ("CR0 with NW but not CD", RegisterName::CR0, 0x2000_0011),
    ("CR0 with bit 32 set", RegisterName::CR0, 1 << 32 | 0x11),
    (
        "CR4 with VMXE, which children don't get",
        RegisterName::CR4,
        0x2000,
    ),
    (
        "CR4 with OSXSAVE, without XSAVE in the CPUID table",
        RegisterName::CR4,
        0x4_0000,
    ),
    (
        "EFER with LME, without Intel 64 in the CPUID table",
        RegisterName::EFER,
        0x100,
    ),
    ("CR3 above MAXPHYADDR", RegisterName::CR3, 1 << 36),
    (
        "a non-canonical LSTAR",
        RegisterName::LSTAR,
        0x0000_8000_0000_0000,
    ),
    ("STAR with bits 31:0 set", RegisterName::STAR, 1),
    (
        "a TSC deadline, which hv keeps zero",
        RegisterName::TSC_DEADLINE,
        1,
    ),
    (
        "a pending event 1, which hv keeps zero",
        RegisterName::PENDING_EVENT1,
        1,
    ),
    ("DR7 with bits above 31", RegisterName::DR7, 1 << 32),
    ("CR8 above 15", RegisterName::CR8, 16),
    (
        "a PAT with memory type 2",
        RegisterName::PAT,
        0x0007_0406_0007_0402,
    ),
    ("XCR0 without x87", RegisterName::XFEM, 0),
    (
        "a present CS with reserved attribute bits",
        RegisterName::CS,
        CS_RESERVED << 112 | 0xffff << 64,
    ),
    ("a GDTR whose padding isn't zero", RegisterName::GDTR, 1),
    (
        "a pending interruption of reserved type 1",
        RegisterName::PENDING_INTERRUPTION,
        0b11,
    ),
];

/// SetVpRegisters refuses invalid values for VP 0 of `child`, a child in setup, and leaves the
/// VP's registers as they were; it still sets valid values afterwards. A STAR with bits 31:0 set
/// is invalid only where the VP's processors reserve them, as Intel 64 processors do and AMD's
/// don't (the world case's `reserved_star`).
pub fn check(h: &mut Harness, child: u64) {
    let star_valid = x86::vmmcall();
    for (what, name, value) in INVALID {
        if name == RegisterName::STAR && star_valid {
            continue;
        }
        let before = get(child, name);
        let refused = set(child, &[(name, value)]) == Status::INVALID_REGISTER_VALUE;
        h.check(
            format_args!("{what} fails with INVALID_REGISTER_VALUE, and the VP keeps its value"),
            refused && before.is_ok() && get(child, name) == before,
        );
    }
    let names = [RegisterName::RAX, RegisterName::RFLAGS];
    let before = names.map(|name| get(child, name));
    let mixed = [(RegisterName::RAX, 0x1234), (RegisterName::RFLAGS, 0)];
    let refused = set(child, &mixed) == Status::INVALID_REGISTER_VALUE;
    h.check(
        "SetVpRegisters with a valid RAX and an invalid RFLAGS sets neither",
        refused && before.iter().all(Result::is_ok) && names.map(|name| get(child, name)) == before,
    );
    let valid = [(RegisterName::RAX, 0x1234), (RegisterName::RFLAGS, 0x202)];
    h.check(
        "SetVpRegisters still sets valid values afterwards",
        set(child, &valid) == Status::SUCCESS
            && get(child, RegisterName::RAX) == Ok(0x1234)
            && get(child, RegisterName::RFLAGS) == Ok(0x202),
    );
}

/// GetVpRegisters of register `name` of VP 0 of `partition`: its value, or the status.
fn get(partition: u64, name: RegisterName) -> Result<u128, Status> {
    let input = [partition, 1 << 32, u64::from(name.0)];
    // SAFETY: GetVpRegisters writes only the output page.
    let regs = unsafe { hypercall::paged(Control::simple(CallCode::GET_VP_REGISTERS), input) };
    match status(regs) {
        Status::SUCCESS => {
            Ok(u128::from(hypercall::output(0)) | u128::from(hypercall::output(1)) << 64)
        }
        status => Err(status),
    }
}

/// SetVpRegisters of `registers` of VP 0 of `partition`, in one call.
fn set(partition: u64, registers: &[(RegisterName, u128)]) -> Status {
    let header = [partition, (registers.len() as u64) << 32];
    let entries = (registers.iter())
        .flat_map(|&(name, value)| [u64::from(name.0), 0, value as u64, (value >> 64) as u64]);
    // SAFETY: SetVpRegisters writes none of the root's memory but a VP's run page.
    status(unsafe {
        hypercall::paged(
            Control::simple(CallCode::SET_VP_REGISTERS),
            header.into_iter().chain(entries),
        )
    })
}
