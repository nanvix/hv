// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The specifications of [`hv_abi::tlfs`]'s functions that verified code models.
use vstd::prelude::*;

verus! {

/// hv-abi's `tlfs::hypercall_code` with hypercall instruction `i`: the instruction and `RET` at
/// 0h, which a guest calls to make a hypercall; then the 32-bit and 64-bit VTL calls at 4h and Fh,
/// and the VTL returns at 1Bh and 26h, each of which saves the control word's register, puts the
/// call code there, 11h or 12h, and makes the hypercall. `super::hypercall_code` ensures it, and a
/// compile-time check compares that with hv-abi's for both instructions.
pub open spec fn hypercall_code(i: [u8; 3]) -> Seq<u8> {
    i@ + seq![0xc3u8] + seq![0x89u8, 0xc1, 0xb8, 0x11, 0x00, 0x00, 0x00] + i@ + seq![0xc3u8] + seq![
        0x48u8,
        0x89,
        0xc8,
        0xb9,
        0x11,
        0x00,
        0x00,
        0x00,
    ] + i@ + seq![0xc3u8] + seq![0x89u8, 0xc1, 0xb8, 0x12, 0x00, 0x00, 0x00] + i@ + seq![0xc3u8]
        + seq![0x48u8, 0x89, 0xc8, 0xb9, 0x12, 0x00, 0x00, 0x00] + i@ + seq![0xc3u8]
}

} // verus!
