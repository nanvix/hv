// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::tlfs`] for verified crates: its types, its constants as verified constants, and the hypercall
//! page's code as a verified function.
use vstd::prelude::*;

pub use hv_abi::tlfs::*;

pub mod flush_flags;
pub mod reference_tsc_page;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

pub const VARIABLE_HEADER_SHIFT: u32 = 17;

pub const MAX_VARIABLE_HEADER: u16 = 0x3ff;

pub const FAST_PAIRS: usize = 7;

pub const FAST_PAIRS_32: usize = 1;

pub const SPARSE_4K: u64 = 0;

pub const REFERENCE_TIME_HZ: u64 = 10_000_000;

pub const VMCALL: [u8; 3] = [0x0f, 0x01, 0xc1];

pub const VMMCALL: [u8; 3] = [0x0f, 0x01, 0xd9];

pub const INT3: u8 = 0xcc;

pub const HYPERCALL_CODE_SIZE: usize = 0x32;

/// hv-abi's `tlfs::hypercall_code` with hypercall instruction `instruction`, again, verified
/// against its specification (`spec::hypercall_code`). A check at compile time compares it with
/// hv-abi's for both instructions, byte for byte.
pub const fn hypercall_code(instruction: [u8; 3]) -> (code: [u8; HYPERCALL_CODE_SIZE])
    ensures
        code@ == spec::hypercall_code(instruction),
{
    let [i0, i1, i2] = instruction;
    // 0h: the instruction; RET.
    let code = [
        i0,
        i1,
        i2,
        0xc3,
        // 4h, the 32-bit VTL call: MOV ECX, EAX; MOV EAX, 11h; the instruction; RET.
        0x89,
        0xc1,
        0xb8,
        0x11,
        0x00,
        0x00,
        0x00,
        i0,
        i1,
        i2,
        0xc3,
        // Fh, the 64-bit VTL call: MOV RAX, RCX; MOV ECX, 11h; the instruction; RET.
        0x48,
        0x89,
        0xc8,
        0xb9,
        0x11,
        0x00,
        0x00,
        0x00,
        i0,
        i1,
        i2,
        0xc3,
        // 1Bh, the 32-bit VTL return: as the call, with 12h.
        0x89,
        0xc1,
        0xb8,
        0x12,
        0x00,
        0x00,
        0x00,
        i0,
        i1,
        i2,
        0xc3,
        // 26h, the 64-bit VTL return: as the call, with 12h.
        0x48,
        0x89,
        0xc8,
        0xb9,
        0x12,
        0x00,
        0x00,
        0x00,
        i0,
        i1,
        i2,
        0xc3,
    ];
    proof {
        assert(code@ =~= spec::hypercall_code(instruction));
    }
    code
}

} // verus!

const _: () = {
    assert!(VARIABLE_HEADER_SHIFT == hv_abi::tlfs::VARIABLE_HEADER_SHIFT);
    assert!(MAX_VARIABLE_HEADER == hv_abi::tlfs::MAX_VARIABLE_HEADER);
    assert!(FAST_PAIRS == hv_abi::tlfs::FAST_PAIRS);
    assert!(FAST_PAIRS_32 == hv_abi::tlfs::FAST_PAIRS_32);
    assert!(SPARSE_4K == hv_abi::tlfs::SPARSE_4K);
    assert!(REFERENCE_TIME_HZ == hv_abi::tlfs::REFERENCE_TIME_HZ);
    let mut i = 0;
    while i < 3 {
        assert!(VMCALL[i] == hv_abi::tlfs::VMCALL[i]);
        assert!(VMMCALL[i] == hv_abi::tlfs::VMMCALL[i]);
        i += 1;
    }
    assert!(INT3 == hv_abi::tlfs::INT3);
    assert!(HYPERCALL_CODE_SIZE == hv_abi::tlfs::HYPERCALL_CODE_SIZE);
    let vmcall = hypercall_code(VMCALL);
    let vmmcall = hypercall_code(VMMCALL);
    let mut j = 0;
    while j < HYPERCALL_CODE_SIZE {
        assert!(vmcall[j] == hv_abi::tlfs::hypercall_code(hv_abi::tlfs::VMCALL)[j]);
        assert!(vmmcall[j] == hv_abi::tlfs::hypercall_code(hv_abi::tlfs::VMMCALL)[j]);
        j += 1;
    }
};
