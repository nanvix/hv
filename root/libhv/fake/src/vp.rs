// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VPs and their run pages, registers, and state, and what a VP's runs do, which the tests
//! script.

use std::alloc::{self, Layout};
use std::collections::{BTreeMap, VecDeque};
use std::io;
use std::mem;
use std::ptr::{self, NonNull};
use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use libhv::RunPage;
use libhv::hv_abi::event::InterruptType;
use libhv::hv_abi::hypercall::Status;
use libhv::hv_abi::message::{
    HypercallIntercept, InterceptHeader, InterruptionDeliverable, InvalidVpRegister,
    IoPortIntercept, MemoryIntercept, Message, MessageHeader, MessageType, MsrIntercept,
    PAYLOAD_SIZE,
};
use libhv::hv_abi::run_page::RegisterPage;
use libhv::hv_abi::vp::StateType;
use libhv::uapi;

use crate::fail;

/// What a VP does in one run: it changes the run page, as hv does when the VP exits.
pub(crate) type Run = Box<dyn FnOnce(RunView<'_>) + Send>;

/// What a run sees of its VP's run page: the exit's message, and the register page. It never sees
/// `immediate_exit`, which other threads may set while the VP runs.
pub struct RunView<'a> {
    pub message: &'a mut Message,
    pub registers: &'a mut RegisterPage,
}

pub(crate) struct Vp {
    pub(crate) run_page: RunPagePtr,
    /// What the VP's next runs do, first to last.
    pub(crate) runs: VecDeque<Run>,
    /// The runs that entered the VP.
    pub(crate) dispatches: u64,
    /// The runs that ended with an exit for the VMM.
    pub(crate) vmm_exits: u64,
    /// The registers that libhv set, by name.
    pub(crate) registers: BTreeMap<u32, u128>,
    /// The CPUID table, by leaf, subleaf, and flags: EAX, EBX, ECX, and EDX.
    pub(crate) cpuid: BTreeMap<(u32, u32, u32), [u32; 4]>,
    /// The events asserted, in order.
    pub(crate) interrupts: Vec<(InterruptType, u32)>,
    /// The XSAVE state.
    xsave: Vec<u8>,
    /// Whether a thread runs the VP.
    running: Arc<AtomicBool>,
}

/// The size of a VP's XSAVE state in the fake, which keeps it fixed: hv's follows the features
/// that the VP's CPUID enables, and holds more than a page with AVX-512's.
const XSAVE_SIZE: usize = 5096;

/// Fails a state request for a type other than XSAVE: v0's APIC state needs hv's APIC.
fn xsave_only(status: &mut u16, state: u32) -> io::Result<()> {
    match StateType(state) {
        StateType::XSAVE => Ok(()),
        StateType::APIC => fail(
            status,
            io::ErrorKind::Unsupported,
            Status::FEATURE_UNAVAILABLE,
        ),
        _ => fail(
            status,
            io::ErrorKind::InvalidInput,
            Status::INVALID_PARAMETER,
        ),
    }
}

impl Vp {
    pub(crate) fn new(run_page: RunPagePtr) -> Self {
        Self {
            run_page,
            runs: VecDeque::new(),
            dispatches: 0,
            vmm_exits: 0,
            registers: BTreeMap::new(),
            cpuid: BTreeMap::new(),
            interrupts: Vec::new(),
            xsave: vec![0; XSAVE_SIZE],
            running: Arc::default(),
        }
    }

    pub(crate) fn get_state(&self, arg: &mut uapi::VpState) -> io::Result<()> {
        xsave_only(&mut arg.status, arg.state)?;
        // hvdrv reports the state's size even when the buffer is too small for it, to the byte,
        // and then copies nothing.
        let size = mem::replace(&mut arg.size, XSAVE_SIZE as u64);
        if XSAVE_SIZE as u64 > size {
            let full = io::ErrorKind::StorageFull;
            return fail(&mut arg.status, full, Status::INSUFFICIENT_BUFFER);
        }
        let buffer = ptr::with_exposed_provenance_mut(arg.buffer as usize);
        // SAFETY: libhv passes a buffer that's valid for writes of its size.
        unsafe { slice::from_raw_parts_mut(buffer, XSAVE_SIZE) }.copy_from_slice(&self.xsave);
        Ok(())
    }

    /// Restores the XSAVE state. Its size follows the VP's CPUID, which a restore doesn't change,
    /// so hv refuses a state of another size as malformed.
    pub(crate) fn set_state(&mut self, arg: &mut uapi::VpState) -> io::Result<()> {
        xsave_only(&mut arg.status, arg.state)?;
        if arg.size != XSAVE_SIZE as u64 {
            let invalid = io::ErrorKind::InvalidInput;
            return fail(&mut arg.status, invalid, Status::INVALID_PARAMETER);
        }
        let buffer = ptr::with_exposed_provenance(arg.buffer as usize);
        // SAFETY: libhv passes a buffer that's valid for reads of its size.
        self.xsave
            .copy_from_slice(unsafe { slice::from_raw_parts(buffer, XSAVE_SIZE) });
        Ok(())
    }

    /// Claims the VP for a run: as in hvdrv, a VP runs on one thread at a time, and another run
    /// fails with `EBUSY`.
    pub(crate) fn claim(&self) -> io::Result<Claim> {
        if self.running.swap(true, Ordering::Acquire) {
            return Err(io::ErrorKind::ResourceBusy.into());
        }
        Ok(Claim(self.running.clone()))
    }

    pub(crate) fn is_running(&self) -> bool {
        self.running.load(Ordering::Acquire)
    }

    /// The VP, for a request that needs it idle: hvdrv claims the VP for such a request as for a
    /// run, so the request fails with `EBUSY` while a thread runs the VP.
    pub(crate) fn idle(&mut self) -> io::Result<&mut Self> {
        if self.is_running() {
            return Err(io::ErrorKind::ResourceBusy.into());
        }
        Ok(self)
    }
}

/// A run's claim on its VP, which ends with the run, even if the run panics.
pub(crate) struct Claim(Arc<AtomicBool>);

impl Drop for Claim {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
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

/// A message of `kind` with `payload`.
pub fn message<T: Payload>(kind: MessageType, payload: T) -> Message {
    const { assert!(size_of::<T>() <= PAYLOAD_SIZE) };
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
    // SAFETY: The payload has room for a `T`, which has no padding, so every byte that the write
    // leaves is initialized.
    unsafe {
        message
            .payload
            .as_mut_ptr()
            .cast::<T>()
            .write_unaligned(payload)
    };
    message
}

/// A payload that [`message`] takes: one of hv-abi's message payloads, or a `u64`. None has
/// padding, so a message holds initialized bytes only.
pub trait Payload: Copy + sealed::Sealed {}

mod sealed {
    pub trait Sealed {}
}

macro_rules! payloads {
    ($($payload:ty),*) => {
        $(
            impl sealed::Sealed for $payload {}
            impl Payload for $payload {}
        )*
    };
}

payloads!(
    InterceptHeader,
    IoPortIntercept,
    MemoryIntercept,
    MsrIntercept,
    HypercallIntercept,
    InterruptionDeliverable,
    InvalidVpRegister,
    u64
);
