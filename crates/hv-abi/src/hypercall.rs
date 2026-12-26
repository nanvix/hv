// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hypercall calling convention, which follows the Hyper-V TLFS; the call codes and their
//! semantics are hv's own.
//!
//! Only the root kernel calls hv, with `VMCALL` at CPL 0: at any other CPL, `VMCALL` raises #UD,
//! and a child's `VMCALL` goes to its VMM. On a processor whose CPUID.0 vendor is `AuthenticAMD`
//! or `HygonGenuine`, where `VMCALL` raises #UD, the hypercall instruction is `VMMCALL`, with the
//! same convention, so these docs' `VMCALL` means either.
//! - `RCX` holds the [`Control`] word: the [`CallCode`], whether the call is fast, and, for a rep
//!   call, its rep count and rep start index.
//! - `RDX` and `R8` hold the guest-physical addresses of the input and output pages: page aligned,
//!   and in root RAM; a call without an output ignores `R8`. A fast call passes its inputs in `RDX`
//!   and `R8` instead, and returns its outputs there.
//! - `RAX` returns the [`CallResult`]: the [`Status`], and the reps completed.
//!
//! hv copies the input in before it validates it, and writes the output once, after the call has
//! its result, so the root can't change an input that hv has checked. hv preserves the other
//! registers, and `RDX` and `R8` too, unless the call succeeds and its [`CallCode`] names an output
//! there.
//!
//! # Rep calls
//! A rep call's input page holds a fixed header, followed by one element per rep if the call's
//! reps take one, and its output page, if the call has one, one element per rep. hv processes the
//! reps from the rep start index up to the rep count, in order, and counts the reps completed from
//! rep 0:
//! - When all reps succeed, the call returns [`Status::SUCCESS`] with the rep count as the reps
//!   completed.
//! - When a rep fails, the call returns its status, with the index of the failing rep as the reps
//!   completed. The reps before it keep their effect, and the failing rep has none.
//! - To bound the time a call holds the CPU, hv may stop before the last rep, once it has
//!   completed at least one. It then sets the rep start index in `RCX` to the first rep it didn't
//!   process, and returns without advancing `RIP`, so the root takes any pending interrupt and
//!   executes the same `VMCALL` again.
//!
//! A simple call returns its status with zero reps completed. A malformed control word fails with
//! [`Status::INVALID_HYPERCALL_INPUT`], as in the TLFS: a reserved bit set, a fast flag that
//! doesn't match the call, a rep field set in a simple call, a rep call whose rep count isn't above
//! its rep start index (so a rep count of zero, too), or a rep count above the call's limit.

/// The size of an input or output page.
pub const PAGE_SIZE: usize = 4096;

/// The control word, in `RCX`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Control(pub u64);

impl Control {
    /// The call code, in bits 15:0.
    pub const CODE: u64 = 0xffff;
    /// The fast flag, bit 16.
    pub const FAST: u64 = 1 << 16;
    /// The rep count, in bits 43:32.
    pub const REP_COUNT_SHIFT: u32 = 32;
    /// The rep start index, in bits 59:48.
    pub const REP_START_SHIFT: u32 = 48;
    /// The largest rep count or rep start index.
    pub const MAX_REPS: u16 = 0xfff;
    /// The bits that must be zero.
    pub const RESERVED: u64 = !(Self::CODE
        | Self::FAST
        | (Self::MAX_REPS as u64) << Self::REP_COUNT_SHIFT
        | (Self::MAX_REPS as u64) << Self::REP_START_SHIFT);

    /// A simple call that passes its input and output in memory.
    pub const fn simple(code: CallCode) -> Self {
        Self(code.0 as u64)
    }

    /// A fast call, whose input and output are in `RDX` and `R8`.
    pub const fn fast(code: CallCode) -> Self {
        Self(code.0 as u64 | Self::FAST)
    }

    /// A rep call of `count` reps from rep 0, or `None` if `count` is zero or above
    /// [`Self::MAX_REPS`].
    pub const fn rep(code: CallCode, count: u16) -> Option<Self> {
        if count == 0 || count > Self::MAX_REPS {
            return None;
        }
        Some(Self(
            code.0 as u64 | (count as u64) << Self::REP_COUNT_SHIFT,
        ))
    }

    /// This rep call from rep `start` on, as hvdrv continues a call from its first rep that didn't
    /// complete, or `None` if `start` isn't below the rep count.
    pub const fn with_rep_start(self, start: u16) -> Option<Self> {
        if start >= self.rep_count() {
            return None;
        }
        let field = (Self::MAX_REPS as u64) << Self::REP_START_SHIFT;
        Some(Self(
            self.0 & !field | (start as u64) << Self::REP_START_SHIFT,
        ))
    }

    pub const fn code(self) -> CallCode {
        CallCode(self.0 as u16)
    }

    pub const fn is_fast(self) -> bool {
        self.0 & Self::FAST != 0
    }

    pub const fn rep_count(self) -> u16 {
        (self.0 >> Self::REP_COUNT_SHIFT) as u16 & Self::MAX_REPS
    }

    pub const fn rep_start(self) -> u16 {
        (self.0 >> Self::REP_START_SHIFT) as u16 & Self::MAX_REPS
    }
}

/// The result value, in `RAX`: the status in bits 15:0, and the reps completed in bits 43:32.
/// The other bits are zero.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallResult(pub u64);

impl CallResult {
    /// The reps completed, in bits 43:32.
    pub const REPS_SHIFT: u32 = 32;

    /// The result of a call with `status` and `reps` completed, or `None` if `reps` is above
    /// [`Control::MAX_REPS`].
    pub const fn new(status: Status, reps: u16) -> Option<Self> {
        if reps > Control::MAX_REPS {
            return None;
        }
        Some(Self(status.0 as u64 | (reps as u64) << Self::REPS_SHIFT))
    }

    pub const fn status(self) -> Status {
        Status(self.0 as u16)
    }

    pub const fn reps_completed(self) -> u16 {
        (self.0 >> Self::REPS_SHIFT) as u16 & Control::MAX_REPS
    }
}

/// A call's status, with the TLFS's `HV_STATUS` values and the meanings below.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Status(pub u16);

impl Status {
    pub const SUCCESS: Self = Self(0x0000);
    /// The call code is unknown.
    pub const INVALID_HYPERCALL_CODE: Self = Self(0x0002);
    /// The control word is malformed.
    pub const INVALID_HYPERCALL_INPUT: Self = Self(0x0003);
    /// The input or output page isn't page aligned.
    pub const INVALID_ALIGNMENT: Self = Self(0x0004);
    /// An input field is out of range, or a reserved field isn't zero.
    pub const INVALID_PARAMETER: Self = Self(0x0005);
    /// A page or frame that the call names isn't root RAM that the call may use.
    pub const ACCESS_DENIED: Self = Self(0x0006);
    /// The partition's phase doesn't allow the call: setup, or finalized.
    pub const INVALID_PARTITION_STATE: Self = Self(0x0007);
    /// The property is unknown, or can't be written.
    pub const UNKNOWN_PROPERTY: Self = Self(0x0009);
    /// The value is invalid for the property.
    pub const PROPERTY_VALUE_OUT_OF_RANGE: Self = Self(0x000a);
    /// hv's pool can't hold the metadata that the call needs. The root deposits memory and calls
    /// again, from the first rep that didn't complete. A deposit that fails with this status can't
    /// succeed by depositing more, so the root fails the request (hvdrv returns `ENOMEM`). Either
    /// the pool is at the capacity that hv fixed at boot, until deletions free metadata, or
    /// removing the page from the root's mappings needs a page-table split for which hv's
    /// boot-time memory has no table left, which nothing frees.
    pub const INSUFFICIENT_MEMORY: Self = Self(0x000b);
    /// The partition doesn't exist, or the call doesn't apply to it (such as the root for a
    /// child-only call).
    pub const INVALID_PARTITION_ID: Self = Self(0x000d);
    /// The VP doesn't exist, or its index is above the partition's limit.
    pub const INVALID_VP_INDEX: Self = Self(0x000e);
    /// The VP's state doesn't allow the call: it's running, or it's shut down.
    pub const INVALID_VP_STATE: Self = Self(0x0015);
    /// What the call would create is in use: a mapped guest page, a frame shared with a child, a
    /// run page, or an existing VP.
    pub const OBJECT_IN_USE: Self = Self(0x0019);
    /// hv has nothing left to give, and depositing doesn't help: no free pool frame to withdraw,
    /// or no room for another partition (the discovery leaf `LEAF_LIMITS`).
    pub const NO_RESOURCES: Self = Self(0x001d);
    /// The call or option isn't available: see the features in the discovery leaves.
    pub const FEATURE_UNAVAILABLE: Self = Self(0x001e);
    /// The output buffer is too small. `GET_VP_STATE` still reports the size that it needs.
    pub const INSUFFICIENT_BUFFER: Self = Self(0x0033);
    /// A CPUID entry sets a feature that hv doesn't support for children.
    pub const CPUID_FEATURE_VALIDATION_ERROR: Self = Self(0x003c);
    /// A CPUID entry enables an XSAVE feature that hv doesn't support for children.
    pub const CPUID_XSAVE_FEATURE_VALIDATION_ERROR: Self = Self(0x003d);
    /// A register value is invalid for the VP.
    pub const INVALID_REGISTER_VALUE: Self = Self(0x0050);
    /// hv doesn't support the register name.
    pub const UNKNOWN_REGISTER_NAME: Self = Self(0x0087);
}

/// A call code, in bits 15:0 of the [`Control`] word; code 0 is invalid. The high byte is the
/// call's class, whose number is its bit in the privileges discovery leaf: 0, partitions; 1,
/// memory; 2, VPs; 3, translation and events; 4, policy; 5, diagnostics. A call is simple unless
/// its documentation says that it's fast or rep.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CallCode(pub u16);

impl CallCode {
    /// The call's class.
    pub const fn class(self) -> u8 {
        (self.0 >> 8) as u8
    }

    /// Every call that hv serves, in code order (docs/abi.md, "Calls"). A new call joins this list,
    /// which hv-hypercall's tests check against the dispatcher's control-word forms, and from which
    /// the root payloads take the codes that name no call.
    pub const CALLS: [CallCode; 27] = [
        CallCode::CREATE_PARTITION,
        CallCode::DELETE_PARTITION,
        CallCode::GET_PARTITION_PROPERTY,
        CallCode::SET_PARTITION_PROPERTY,
        CallCode::FINALIZE_PARTITION,
        CallCode::DEPOSIT_MEMORY,
        CallCode::WITHDRAW_MEMORY,
        CallCode::MAP_GPA_PAGES,
        CallCode::UNMAP_GPA_PAGES,
        CallCode::PROTECT_GPA_PAGES,
        CallCode::QUERY_GPA_PAGES,
        CallCode::CREATE_VP,
        CallCode::DELETE_VP,
        CallCode::DISPATCH_VP,
        CallCode::GET_VP_REGISTERS,
        CallCode::SET_VP_REGISTERS,
        CallCode::GET_VP_STATE,
        CallCode::SET_VP_STATE,
        CallCode::TRANSLATE_GVA,
        CallCode::ASSERT_INTERRUPT,
        CallCode::ASSERT_VIRTUAL_INTERRUPT,
        CallCode::GET_SUPPORTED_CPUID,
        CallCode::SET_VP_CPUID,
        CallCode::SET_MSR_POLICY,
        CallCode::SET_HYPERCALL_POLICY,
        CallCode::LOG_READ,
        CallCode::STATS,
    ];
}

const _: () = {
    assert!(size_of::<Control>() == 8);
    assert!(size_of::<CallResult>() == 8);
    assert!(size_of::<Status>() == 2);
    assert!(size_of::<CallCode>() == 2);
};

#[cfg(test)]
mod tests;
