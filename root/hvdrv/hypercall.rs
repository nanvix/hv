// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Hypercalls (docs/abi.md, "Calling convention"): the pages that hvdrv lends hv for a call's input
//! and output, and the errnos that the calls' statuses map to (docs/hvdrv.md, "Errors").

use core::mem::MaybeUninit;

use kernel::{
    bindings,
    page::Page,
    prelude::*,
    transmute::{AsBytes, FromBytes},
    uaccess::{UserSliceReader, UserSliceWriter},
};

use crate::{
    cpu, helpers,
    hv_abi::hypercall::{CallCode, CallResult, Control, Status},
};

/// A call's input and output pages: root RAM that only the call uses.
pub(crate) struct Pages {
    input: Page,
    output: Page,
}

impl Pages {
    pub(crate) fn new() -> Result<Self> {
        Ok(Self {
            input: Page::alloc_page(GFP_KERNEL | __GFP_ZERO)?,
            output: Page::alloc_page(GFP_KERNEL | __GFP_ZERO)?,
        })
    }

    /// Writes `value` at byte `offset` of the input page.
    pub(crate) fn write<T: AsBytes + ?Sized>(&self, offset: usize, value: &T) -> Result {
        let bytes = value.as_bytes();
        // SAFETY: `bytes` is valid for reads of its length, and nothing else uses the input page.
        unsafe { self.input.write_raw(bytes.as_ptr(), offset, bytes.len()) }
    }

    /// Copies `len` bytes from `reader` to the start of the input page.
    pub(crate) fn copy_in(&self, reader: &mut UserSliceReader, len: usize) -> Result {
        // SAFETY: Nothing else uses the input page.
        unsafe { self.input.copy_from_user_slice_raw(reader, 0, len) }
    }

    /// Copies `len` bytes from the start of the output page to `writer`.
    pub(crate) fn copy_out(&self, writer: &mut UserSliceWriter, len: usize) -> Result {
        let mut bytes = KVec::from_elem(0u8, len, GFP_KERNEL)?;
        // SAFETY: `bytes` is valid for writes of `len` bytes, and nothing else uses the output page.
        unsafe { self.output.read_raw(bytes.as_mut_ptr(), 0, len)? };
        writer.write_slice(&bytes)
    }

    /// Reads a `T` at byte `offset` of the output page.
    pub(crate) fn read<T: FromBytes>(&self, offset: usize) -> Result<T> {
        read(&self.output, offset)
    }

    /// Reads a `T` at byte `offset` of the input page.
    pub(crate) fn read_input<T: FromBytes>(&self, offset: usize) -> Result<T> {
        read(&self.input, offset)
    }

    /// Makes the simple call `code`, whose input is in the input page.
    pub(crate) fn simple(&self, code: CallCode) -> Status {
        // SAFETY: `self` owns both pages, which are root RAM, and nothing else uses them.
        let (result, ..) =
            unsafe { cpu::hypercall(Control::simple(code).0, gpa(&self.input), gpa(&self.output)) };
        CallResult(result).status()
    }

    /// Makes the rep call `code`, whose input is in the input page, for its reps from `start` to
    /// `count`. hv continues the call by itself until every rep completes or one fails.
    pub(crate) fn rep(&self, code: CallCode, count: u16, start: u16) -> CallResult {
        let Some(control) = Control::rep(code, count).and_then(|rep| rep.with_rep_start(start))
        else {
            return CallResult(Status::INVALID_HYPERCALL_INPUT.0.into());
        };
        // SAFETY: `self` owns both pages, which are root RAM, and nothing else uses them.
        let (result, ..) =
            unsafe { cpu::hypercall(control.0, gpa(&self.input), gpa(&self.output)) };
        CallResult(result)
    }
}

/// Makes the fast call `code` with `rdx` and `r8`, and returns its status and its output in RDX.
pub(crate) fn fast(code: CallCode, rdx: u64, r8: u64) -> (Status, u64) {
    // SAFETY: A fast call names no pages.
    let (result, rdx, _) = unsafe { cpu::hypercall(Control::fast(code).0, rdx, r8) };
    (CallResult(result).status(), rdx)
}

/// The errno that a failed call's `status` maps to (docs/hvdrv.md, "Errors").
pub(crate) fn errno(status: Status) -> Error {
    match status {
        Status::INVALID_PARAMETER
        | Status::UNKNOWN_PROPERTY
        | Status::PROPERTY_VALUE_OUT_OF_RANGE
        | Status::INVALID_VP_INDEX
        | Status::INVALID_REGISTER_VALUE
        | Status::UNKNOWN_REGISTER_NAME
        | Status::CPUID_FEATURE_VALIDATION_ERROR
        | Status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR => EINVAL,
        Status::INVALID_PARTITION_ID => ENOENT,
        Status::OBJECT_IN_USE => EEXIST,
        Status::INVALID_PARTITION_STATE | Status::INVALID_VP_STATE => EBUSY,
        Status::INSUFFICIENT_MEMORY => ENOMEM,
        Status::ACCESS_DENIED => EACCES,
        // hv holds as many partitions as it can, or a state buffer is too small.
        Status::NO_RESOURCES | Status::INSUFFICIENT_BUFFER => ENOSPC,
        Status::FEATURE_UNAVAILABLE | Status::INVALID_HYPERCALL_CODE => {
            Error::from_errno(-(bindings::EOPNOTSUPP as c_int))
        }
        _ => EIO,
    }
}

/// Reads a `T` at byte `offset` of `page`, which one call owns.
fn read<T: FromBytes>(page: &Page, offset: usize) -> Result<T> {
    let mut value = MaybeUninit::<T>::uninit();
    // SAFETY: `value` is valid for writes of a `T`, and only the call that owns `page` uses it.
    unsafe { page.read_raw(value.as_mut_ptr().cast(), offset, size_of::<T>())? };
    // SAFETY: `read_raw` wrote every byte of `value`, and any bytes are a valid `T`.
    Ok(unsafe { value.assume_init() })
}

/// A page's frame number, which is its guest page number for the root.
pub(crate) fn frame(page: &Page) -> u64 {
    // SAFETY: `page` is a valid page.
    let pfn = unsafe { helpers::hvdrv_page_to_pfn(page.as_ptr()) };
    pfn as u64
}

/// A page's guest-physical address, which is its physical address for the root.
fn gpa(page: &Page) -> u64 {
    frame(page) << bindings::PAGE_SHIFT
}
