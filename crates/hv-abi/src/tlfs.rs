// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The TLFS's encoding of the hypercalls that hv handles for a child itself, the calls of its
//! enlightenment fast paths (docs/abi.md, "Enlightenment fast paths"), and the hypercall page's
//! code through which a child's guest makes them ([`hypercall_code`]). hv takes them as OpenVMM's
//! hypercall dispatcher, `hv1_hypercall`, does, so that a call agrees whether hv handles it or
//! forwards it to the VMM.
//!
//! A child's control word has [`Control`](super::hypercall::Control)'s fields and the size of the
//! input's variable header, and hv ignores its other bits, as `hv1_hypercall` does. The 64-bit
//! form passes the control word in RCX, the input page's guest-physical address in RDX, and the
//! result in RAX. The 32-bit form, outside 64-bit mode, passes them in EDX:EAX, EBX:ECX, and
//! EDX:EAX. A fast call passes its input in register pairs instead.
//!
//! The remote flushes (fast path 1) are `HvCallFlushVirtualAddressSpace`, a simple call whose
//! input is a [`FlushHeader`], `HvCallFlushVirtualAddressList`, a rep call with the same header
//! whose reps are [`GvaRange`]s, and their `Ex` forms, whose header is a [`FlushHeaderEx`] with
//! the VP set's banks in the variable header. A flush completes all its reps, or fails:
//! - with `INVALID_HYPERCALL_INPUT` for a malformed control word (rep fields or a variable header
//!   in a call that takes none, or a list's rep count of zero or start index not below it), a
//!   fast input beyond its register pairs, or an input that crosses its page or that hv can't
//!   read, and with `INVALID_ALIGNMENT` for an input page address that isn't 8-byte aligned, all
//!   with zero reps completed;
//! - with `INVALID_PARAMETER` for a VP set that isn't [`SPARSE_4K`] or whose banks don't match
//!   its mask, or a [`FlushFlags::REFUSED`] flag, with its rep start index as the reps completed.
//!
//! Reference time (fast path 4) counts 100 ns units, [`REFERENCE_TIME_HZ`] a second, from the
//! guest's TSC: `(tsc * scale) >> 64`, with a `scale` of `(REFERENCE_TIME_HZ << 64) / hz` for a
//! TSC of `hz` Hz, rounded down. The reference TSC page ([`ReferenceTscPage`]) publishes that
//! scale, with an offset of 0, so that the guest computes it without an exit, and the counter
//! reads the same value. The counter is monotone in the guest's TSC: it never goes backward while
//! the offset stays the same, except when the guest's TSC wraps at 2^64, and only as far as the
//! guest's TSC itself doesn't go backward.

/// The control word's variable header size, in bits 26:17: the input's 8-byte words between its
/// header and its reps.
pub const VARIABLE_HEADER_SHIFT: u32 = 17;
/// The largest variable header size.
pub const MAX_VARIABLE_HEADER: u16 = 0x3ff;

/// The register pairs, 16 bytes each, that hold a fast call's input in the 64-bit form: RDX and
/// R8, then XMM0 to XMM5.
pub const FAST_PAIRS: usize = 7;
/// The register pairs that hold a fast call's input in the 32-bit form: EBX:ECX and EDI:ESI.
pub const FAST_PAIRS_32: usize = 1;

/// `VMCALL`, the hypercall instruction on Intel's processors.
pub const VMCALL: [u8; 3] = [0x0f, 0x01, 0xc1];
/// `VMMCALL`, the hypercall instruction on AMD's and Hygon's processors, where `VMCALL` raises #UD
/// ([`hypercall`](super::hypercall)).
pub const VMMCALL: [u8; 3] = [0x0f, 0x01, 0xd9];
/// `INT3`, which fills the hypercall page after its code, so that a guest that jumps past the code
/// traps.
pub const INT3: u8 = 0xcc;
/// The size of the hypercall page's code ([`hypercall_code`]).
pub const HYPERCALL_CODE_SIZE: usize = 0x32;

/// The code that hv writes at the start of a child's hypercall page, with the processor's
/// hypercall instruction `instruction`, [`VMCALL`] or [`VMMCALL`]. [`INT3`]s fill the rest of the
/// page. It's OpenVMM's emulator's page (`hv1_emulator`), byte for byte, so that a guest finds the
/// same page whether hv or its VMM keeps it (docs/abi.md, "The hypercall page"):
/// - at 0h, the instruction and `RET`, which a guest calls to make a hypercall;
/// - at 4h and Fh, the 32-bit and 64-bit VTL calls, and at 1Bh and 26h, the VTL returns, which the
///   TLFS's VSM code page offsets name. Each saves the control word's register, puts the call
///   code there, 11h for `HvCallVtlCall` or 12h for `HvCallVtlReturn`, and makes the hypercall. A
///   child of hv has VTL 0 alone, so it uses none of them.
pub const fn hypercall_code(instruction: [u8; 3]) -> [u8; HYPERCALL_CODE_SIZE] {
    let [i0, i1, i2] = instruction;
    #[rustfmt::skip]
    let code = [
        // 0h: the instruction; RET.
        i0, i1, i2, 0xc3,
        // 4h, the 32-bit VTL call: MOV ECX, EAX; MOV EAX, 11h; the instruction; RET.
        0x89, 0xc1, 0xb8, 0x11, 0x00, 0x00, 0x00, i0, i1, i2, 0xc3,
        // Fh, the 64-bit VTL call: MOV RAX, RCX; MOV ECX, 11h; the instruction; RET.
        0x48, 0x89, 0xc8, 0xb9, 0x11, 0x00, 0x00, 0x00, i0, i1, i2, 0xc3,
        // 1Bh, the 32-bit VTL return: as the call, with 12h.
        0x89, 0xc1, 0xb8, 0x12, 0x00, 0x00, 0x00, i0, i1, i2, 0xc3,
        // 26h, the 64-bit VTL return: as the call, with 12h.
        0x48, 0x89, 0xc8, 0xb9, 0x12, 0x00, 0x00, 0x00, i0, i1, i2, 0xc3,
    ];
    code
}

/// The input of `HvCallFlushVirtualAddressSpace`, and the header of
/// `HvCallFlushVirtualAddressList`, whose reps follow it as [`GvaRange`]s.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FlushHeader {
    /// The address space, which hv ignores: it flushes them all.
    pub address_space: u64,
    /// The flush's flags.
    pub flags: FlushFlags,
    /// The targets: bit n names the VP whose index is n.
    pub processor_mask: u64,
}

/// The header of the flushes' `Ex` forms, whose targets are a VP set: its format and valid-banks
/// mask here, and its banks in the variable header.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FlushHeaderEx {
    /// The address space, which hv ignores: it flushes them all.
    pub address_space: u64,
    /// The flush's flags.
    pub flags: FlushFlags,
    /// The VP set's format, [`SPARSE_4K`].
    pub vp_set_format: u64,
    /// Bit k is set if the VP set has bank k. The banks follow in that order, one 8-byte word
    /// each.
    pub valid_banks_mask: u64,
}

/// A flush list's rep: a range of guest-virtual pages, which hv ignores, flushing all of them.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GvaRange(pub u64);

/// `HV_GENERIC_SET_SPARSE_4K`, the only VP set format that hv takes: bank k has bit n set for the
/// VP whose index is 64k + n.
pub const SPARSE_4K: u64 = 0;

/// A flush's flags (`HV_FLUSH_*`). hv flushes every translation of each target whatever they say,
/// but refuses the [`Self::REFUSED`] ones.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FlushFlags(pub u64);

impl FlushFlags {
    /// The targets are every VP of the partition, whatever the mask or the VP set says.
    pub const ALL_PROCESSORS: u64 = 1 << 0;
    /// Every address space.
    pub const ALL_VIRTUAL_ADDRESS_SPACES: u64 = 1 << 1;
    /// Only the non-global translations.
    pub const NON_GLOBAL_MAPPINGS_ONLY: u64 = 1 << 2;
    /// A list's ranges are in the extended format.
    pub const USE_EXTENDED_RANGE_FORMAT: u64 = 1 << 3;
    /// The flush names its target VTLs.
    pub const USE_TARGET_VTL: u64 = 1 << 4;
    /// VTL 0 is a target.
    pub const TARGET_VTL_0: u64 = 1 << 8;
    /// VTL 1 is a target.
    pub const TARGET_VTL_1: u64 = 1 << 9;
    /// The flags that fail a flush with `INVALID_PARAMETER`: the reserved ones, and VTL 1 as a
    /// target, since a child has only VTL 0.
    pub const REFUSED: u64 = !(Self::ALL_PROCESSORS
        | Self::ALL_VIRTUAL_ADDRESS_SPACES
        | Self::NON_GLOBAL_MAPPINGS_ONLY
        | Self::USE_EXTENDED_RANGE_FORMAT
        | Self::USE_TARGET_VTL
        | Self::TARGET_VTL_0);
}

/// The reference time's units a second: it counts 100 ns.
pub const REFERENCE_TIME_HZ: u64 = 10_000_000;

/// The reference TSC page, TLFS `HV_REFERENCE_TSC_PAGE`, as hv writes it, whole: a new
/// [`Self::sequence`], the scale, an offset of 0, and zeros. A guest reads the sequence, then the
/// scale and the offset, then the sequence again (the TLFS, and Linux's `hv_read_tsc_page`). If
/// the first read gives [`Self::SEQUENCE_INVALID`], it reads the reference counter instead; if the
/// two reads differ, it reads the page again; otherwise it computes reference time from its TSC,
/// `((tsc * scale) >> 64) + offset`. hv writes the invalid sequence first, then the rest of the
/// page, and the new sequence last.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReferenceTscPage {
    /// The page's sequence number: the partition's count of the pages that hv wrote, from 1,
    /// wrapping past [`Self::SEQUENCE_INVALID`].
    pub sequence: u32,
    /// Zero.
    pub reserved: u32,
    /// The reference time's 100 ns units per TSC tick, a 64.64 fixed-point number.
    pub scale: u64,
    /// Added to the scaled TSC: 0, since the guest's TSC already holds the partition's offset.
    pub offset: i64,
    /// Zero.
    pub reserved_tail: [u64; 509],
}

impl ReferenceTscPage {
    /// The sequence that tells the guest to read the reference counter instead.
    pub const SEQUENCE_INVALID: u32 = 0;
}

const _: () = {
    assert!(size_of::<FlushHeader>() == 24);
    assert!(core::mem::offset_of!(FlushHeader, processor_mask) == 16);
    assert!(size_of::<FlushHeaderEx>() == 32);
    assert!(core::mem::offset_of!(FlushHeaderEx, valid_banks_mask) == 24);
    assert!(size_of::<GvaRange>() == 8 && size_of::<FlushFlags>() == 8);
    assert!(size_of::<ReferenceTscPage>() == 4096);
    assert!(core::mem::offset_of!(ReferenceTscPage, scale) == 8);
    assert!(core::mem::offset_of!(ReferenceTscPage, offset) == 16);
};

#[cfg(test)]
mod tests;
