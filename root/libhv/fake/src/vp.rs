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
    ApicEoi, HypercallIntercept, InterceptHeader, InterruptionDeliverable, InvalidVpRegister,
    IoPortIntercept, MemoryIntercept, Message, MessageHeader, MessageType, MsrIntercept,
    PAYLOAD_SIZE,
};
use libhv::hv_abi::register::RegisterName;
use libhv::hv_abi::run_page::RegisterPage;
use libhv::hv_abi::vp::{InterruptControllerState, StateType};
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
    /// hv's copy of the registers, by name, but for XMM0 to XMM15, which are in the XSAVE state.
    registers: BTreeMap<u32, u128>,
    /// The CPUID table, by leaf, subleaf, and flags: EAX, EBX, ECX, and EDX.
    pub(crate) cpuid: BTreeMap<(u32, u32, u32), [u32; 4]>,
    /// The events asserted, in order.
    pub(crate) interrupts: Vec<(InterruptType, u32)>,
    /// The XSAVE state.
    xsave: Vec<u8>,
    /// Stage B: the APIC state, as `SET_VP_STATE` last set it, or zeros.
    apic: Vec<u8>,
    /// Whether a thread runs the VP.
    running: Arc<AtomicBool>,
}

/// The size of a VP's XSAVE state in the fake, which keeps it fixed: hv's follows the features
/// that the VP's CPUID enables, and holds more than a page with AVX-512's.
const XSAVE_SIZE: usize = 5096;
/// The size of the APIC state: hv-abi's `InterruptControllerState`.
const APIC_SIZE: usize = size_of::<InterruptControllerState>();
/// Where the XSAVE state holds XMM0, in its legacy region as FXSAVE lays it out. XMM1 to XMM15
/// follow it.
const XSAVE_XMM0: usize = 160;
/// The byte of the XSAVE header's `XSTATE_BV` with the SSE bit, which says whether the state holds
/// the XMM registers. Clear, they're in their initial configuration, zeros, whatever the legacy
/// region holds.
const XSTATE_BV: usize = 512;
const XSTATE_SSE: u8 = 1 << 1;

/// The index of register `name`, if it's XMM0 to XMM15.
fn xmm_index(name: u32) -> Option<usize> {
    let index = name
        .checked_sub(RegisterName::XMM0.0)
        .filter(|&index| index < 16)?;
    Some(index as usize)
}

/// XMM register `index` in XSAVE state `xsave`.
fn read_xmm(xsave: &[u8], index: usize) -> u128 {
    if xsave[XSTATE_BV] & XSTATE_SSE == 0 {
        return 0;
    }
    u128::from_le_bytes(*xsave[XSAVE_XMM0 + 16 * index..].first_chunk().unwrap())
}

/// Writes XMM register `index` into XSAVE state `xsave`, which then holds the XMM registers: if
/// it didn't, the others keep their initial zeros.
fn write_xmm(xsave: &mut [u8], index: usize, value: u128) {
    if xsave[XSTATE_BV] & XSTATE_SSE == 0 {
        xsave[XSAVE_XMM0..][..16 * 16].fill(0);
        xsave[XSTATE_BV] |= XSTATE_SSE;
    }
    xsave[XSAVE_XMM0 + 16 * index..][..16].copy_from_slice(&value.to_le_bytes());
}

/// The state type that a request names: XSAVE's, or the APIC's in a stage B partition (`apic`).
/// hv fails the APIC's in a stage A partition, which has no APIC of hv's, and any other type.
fn state_type(status: &mut u16, state: u32, apic: bool) -> io::Result<StateType> {
    let state = StateType(state);
    match state {
        StateType::XSAVE => {}
        StateType::APIC if apic => {}
        StateType::APIC => fail(
            status,
            io::ErrorKind::Unsupported,
            Status::FEATURE_UNAVAILABLE,
        )?,
        _ => fail(
            status,
            io::ErrorKind::InvalidInput,
            Status::INVALID_PARAMETER,
        )?,
    }
    Ok(state)
}

/// Copies `state` into the request's buffer. hvdrv reports the state's size even when the buffer
/// is too small for it, to the byte, and then copies nothing.
fn copy_out(arg: &mut uapi::VpState, state: &[u8]) -> io::Result<()> {
    let size = mem::replace(&mut arg.size, state.len() as u64);
    if state.len() as u64 > size {
        let full = io::ErrorKind::StorageFull;
        return fail(&mut arg.status, full, Status::INSUFFICIENT_BUFFER);
    }
    let buffer = ptr::with_exposed_provenance_mut(arg.buffer as usize);
    // SAFETY: libhv passes a buffer that's valid for writes of its size.
    unsafe { slice::from_raw_parts_mut(buffer, state.len()) }.copy_from_slice(state);
    Ok(())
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
            apic: vec![0; APIC_SIZE],
            running: Arc::default(),
        }
    }

    /// Register `name` in hv's copy, or zero.
    pub(crate) fn register(&self, name: u32) -> u128 {
        match xmm_index(name) {
            Some(index) => read_xmm(&self.xsave, index),
            None => self.registers.get(&name).copied().unwrap_or(0),
        }
    }

    /// Sets register `name` in hv's copy.
    pub(crate) fn set_register(&mut self, name: u32, value: u128) {
        match xmm_index(name) {
            Some(index) => write_xmm(&mut self.xsave, index, value),
            None => {
                self.registers.insert(name, value);
            }
        }
    }

    /// Reads the XSAVE state, which sees the register page's dirty XMM0 to XMM5 in place of hv's,
    /// or, in a stage B partition (`apic`), the APIC state.
    ///
    /// # Safety
    /// As for [`Vp::read`].
    pub(crate) unsafe fn get_state(&self, arg: &mut uapi::VpState, apic: bool) -> io::Result<()> {
        if state_type(&mut arg.status, arg.state, apic)? == StateType::APIC {
            return copy_out(arg, &self.apic);
        }
        let mut xsave = self.xsave.clone();
        // SAFETY: As the caller vouches.
        if let Some(xmm) = unsafe { self.dirty_xmm() } {
            for (index, value) in xmm.into_iter().enumerate() {
                write_xmm(&mut xsave, index, value);
            }
        }
        copy_out(arg, &xsave)
    }

    /// Restores the XSAVE state, or, in a stage B partition (`apic`), the APIC state, over the
    /// register page's dirty fields, which the restore takes. The XSAVE state's size follows the
    /// VP's CPUID, which a restore doesn't change, and the APIC state's is fixed, so hv refuses a
    /// state of another size as malformed.
    ///
    /// # Safety
    /// As for [`Vp::read`].
    pub(crate) unsafe fn set_state(
        &mut self,
        arg: &mut uapi::VpState,
        apic: bool,
    ) -> io::Result<()> {
        let apic = state_type(&mut arg.status, arg.state, apic)? == StateType::APIC;
        let size = if apic { APIC_SIZE } else { XSAVE_SIZE };
        if arg.size != size as u64 {
            let invalid = io::ErrorKind::InvalidInput;
            return fail(&mut arg.status, invalid, Status::INVALID_PARAMETER);
        }
        // SAFETY: As the caller vouches.
        unsafe { self.take_dirty() };
        let buffer = ptr::with_exposed_provenance(arg.buffer as usize);
        // SAFETY: libhv passes a buffer that's valid for reads of its size.
        let state = unsafe { slice::from_raw_parts(buffer, size) };
        if apic {
            self.apic.copy_from_slice(state);
            self.set_register(RegisterName::LATCHED_INIT_SIPI.0, 0);
        } else {
            self.xsave.copy_from_slice(state);
        }
        // SAFETY: As the caller vouches.
        unsafe { self.write_page() };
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
    ApicEoi,
    u64
);
