// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's calls that `HVCALL` makes, with their inputs and outputs in hv-abi's layouts.

use hv_abi::diag::{
    ExitStats, FrameStats, HvStats, LogReadInput, PartitionStats, StatsInput, VpStats,
};
use hv_abi::event::{
    AssertInterruptInput, AssertVirtualInterruptInput, TranslateGvaInput, TranslateGvaOutput,
};
use hv_abi::hypercall::CallCode;
use hv_abi::partition::{GetPropertyInput, PropertyOutput, SetPropertyInput};
use hv_abi::policy::CpuidResult;
use hv_abi::vp::{InterruptControllerState, WakeSet};
use hvdrv_uapi as uapi;

use crate::{Device, Error, Ioctl, Result};

/// A type of hv's inputs and outputs: integers without padding, so that its bytes are all
/// initialized, and any bytes are one.
///
/// # Safety
/// The type has no padding, and every bit pattern of its size is a valid value.
pub(crate) unsafe trait Plain: Sized {}

// SAFETY: An integer.
unsafe impl Plain for u128 {}
// SAFETY: Arrays of such types have no padding between their elements.
unsafe impl<T: Plain, const N: usize> Plain for [T; N] {}
// SAFETY: hv-abi's `repr(C)` structs of integers, which it lays out without padding.
unsafe impl Plain for GetPropertyInput {}
// SAFETY: As above.
unsafe impl Plain for SetPropertyInput {}
// SAFETY: As above.
unsafe impl Plain for PropertyOutput {}
// SAFETY: As above.
unsafe impl Plain for LogReadInput {}
// SAFETY: As above.
unsafe impl Plain for StatsInput {}
// SAFETY: As above.
unsafe impl Plain for HvStats {}
// SAFETY: As above.
unsafe impl Plain for PartitionStats {}
// SAFETY: As above.
unsafe impl Plain for VpStats {}
// SAFETY: As above.
unsafe impl Plain for ExitStats {}
// SAFETY: As above.
unsafe impl Plain for FrameStats {}
// SAFETY: As above.
unsafe impl Plain for CpuidResult {}
// SAFETY: As above.
unsafe impl Plain for AssertInterruptInput {}
// SAFETY: As above.
unsafe impl Plain for AssertVirtualInterruptInput {}
// SAFETY: As above.
unsafe impl Plain for WakeSet {}
// SAFETY: As above.
unsafe impl Plain for InterruptControllerState {}
// SAFETY: As above.
unsafe impl Plain for TranslateGvaInput {}
// SAFETY: As above.
unsafe impl Plain for TranslateGvaOutput {}

/// The bytes of `value`.
pub(crate) fn bytes<T: Plain>(value: &T) -> &[u8] {
    // SAFETY: A `T` has no padding, so its bytes are initialized.
    unsafe { std::slice::from_raw_parts(std::ptr::from_ref(value).cast(), size_of::<T>()) }
}

/// The bytes of `value`, to write.
pub(crate) fn bytes_mut<T: Plain>(value: &mut T) -> &mut [u8] {
    // SAFETY: Any bytes are a `T`.
    unsafe { std::slice::from_raw_parts_mut(std::ptr::from_mut(value).cast(), size_of::<T>()) }
}

/// Makes hv's call `code`, which `name` names in errors, with `input`, and gets the start of its
/// output page in `output`. Each is at most a page.
///
/// # Safety
/// If the call changes a VP's state, the caller holds the VP shared, so that no Rust reference
/// covers its run page, which hv rewrites.
pub(crate) unsafe fn hvcall(
    device: &dyn Device,
    name: &'static str,
    code: CallCode,
    input: &[u8],
    output: &mut [u8],
) -> Result<()> {
    let mut arg = uapi::Hvcall {
        code: code.0,
        input_size: input.len() as u32,
        input: input.as_ptr() as u64,
        output: output.as_mut_ptr() as u64,
        output_size: output.len() as u32,
        ..Default::default()
    };
    // SAFETY: `input` and `output` are valid for their sizes, and the caller vouches for the run
    // page.
    let result = unsafe { device.ioctl(Ioctl::Hvcall(&mut arg)) };
    Error::check(name, result, arg.status)
}
