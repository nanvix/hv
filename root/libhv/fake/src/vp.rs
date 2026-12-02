// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VPs and their run pages, and what a VP's runs do, which the tests script.

use std::alloc::{self, Layout};
use std::collections::VecDeque;
use std::ptr::NonNull;

use libhv::RunPage;
use libhv::hv_abi::message::{Message, MessageHeader, MessageType, PAYLOAD_SIZE};

/// What a VP does in one run: it changes the run page, as hv does when the VP exits.
pub(crate) type Run = Box<dyn FnOnce(&mut RunPage) + Send>;

pub(crate) struct Vp {
    pub(crate) run_page: RunPagePtr,
    /// What the VP's next runs do, first to last.
    pub(crate) runs: VecDeque<Run>,
}

impl Vp {
    pub(crate) fn new(run_page: RunPagePtr) -> Self {
        Self {
            run_page,
            runs: VecDeque::new(),
        }
    }
}

/// A run page that the fake allocated, zeroed. The fake never frees it, so that it stays valid
/// however libhv uses it.
#[derive(Clone, Copy)]
pub(crate) struct RunPagePtr(pub(crate) NonNull<RunPage>);

// SAFETY: The fake writes a run page only within a request for its VP, while libhv references it
// only through `immediate_exit`'s atomic, from any thread.
unsafe impl Send for RunPagePtr {}

impl RunPagePtr {
    pub(crate) fn new() -> Self {
        let layout = Layout::new::<RunPage>();
        // SAFETY: A run page isn't zero-sized, and zeros are a valid one.
        let page = unsafe { alloc::alloc_zeroed(layout) };
        Self(NonNull::new(page.cast()).unwrap_or_else(|| alloc::handle_alloc_error(layout)))
    }
}

/// A message of `kind` with `payload`, which must be a struct of integers without padding, such
/// as hv-abi's message payloads.
pub fn message<T: Copy>(kind: MessageType, payload: T) -> Message {
    assert!(size_of::<T>() <= PAYLOAD_SIZE);
    let header = MessageHeader {
        kind,
        payload_size: size_of::<T>() as u8,
        flags: 0,
        reserved: 0,
        id: 0,
    };
    let mut message = Message {
        header,
        payload: [0; PAYLOAD_SIZE],
    };
    // SAFETY: The payload has room for a `T`, which has no padding to leave bytes uninitialized.
    unsafe {
        message
            .payload
            .as_mut_ptr()
            .cast::<T>()
            .write_unaligned(payload)
    };
    message
}
