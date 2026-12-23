// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VPs: their run pages, and dispatching them.

use std::io;
use std::ptr::{self, NonNull};
use std::sync::Arc;
use std::sync::atomic::AtomicU8;

use hv_abi::hypercall::{CallCode, Status};
use hv_abi::partition::PartitionId;
use hv_abi::register::{RegisterAssoc, RegisterName};
use hv_abi::vp::{
    GET_REGISTERS_MAX, InterruptControllerState, SET_REGISTERS_MAX, StateType, VpIndex,
    VpRegistersHeader,
};
use hvdrv_uapi as uapi;

use crate::exit::Exit;
use crate::hvcall::{self, Plain, bytes, bytes_mut};
use crate::{Device, Error, Ioctl, Result, RunPage};

/// One of a partition's VPs, with its run page, which hv, hvdrv, and the VMM share (docs/abi.md,
/// "The run page"). Dropping it deletes the VP.
///
/// hv writes the run page while the VP runs, and when a call changes the VP's state, which
/// `&self` methods do; so only `&mut self` methods reference the run page, apart from
/// [`Vp::immediate_exit`].
pub struct Vp {
    pub(crate) device: Arc<dyn Device>,
    pub(crate) partition: PartitionId,
    pub(crate) index: VpIndex,
    run_page: NonNull<RunPage>,
}

// SAFETY: The run page is the VP's own mapping, which any thread may use as the VP's methods do.
unsafe impl Send for Vp {}
// SAFETY: `&self` methods reference the run page only through `immediate_exit`'s atomic, so hv may
// write it while threads share the VP.
unsafe impl Sync for Vp {}

/// How a dispatch ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DispatchOutcome {
    /// The VP exited to the VMM, and the run page holds the exit's message: [`Vp::exit`].
    Exit,
    /// `immediate_exit` or a signal ended the dispatch, before or while the VP ran.
    Cancelled,
}

impl Vp {
    pub(crate) fn create(
        device: &Arc<dyn Device>,
        partition: PartitionId,
        index: u32,
    ) -> Result<Self> {
        let mut arg = uapi::CreateVp {
            partition: partition.0,
            vp: index,
            ..Default::default()
        };
        // SAFETY: CREATE_VP's argument names no memory.
        let result = unsafe { device.ioctl(Ioctl::CreateVp(&mut arg)) };
        Error::check("CREATE_VP", result, arg.status)?;
        let vp = |run_page| Self {
            device: device.clone(),
            partition,
            index: VpIndex(index),
            run_page,
        };
        match device.map_run_page(arg.run_page_offset) {
            Ok(run_page) => Ok(vp(run_page)),
            Err(error) => {
                delete(&**device, partition, VpIndex(index));
                Err(Error::io("mmap of the run page", error))
            }
        }
    }

    pub fn index(&self) -> VpIndex {
        self.index
    }

    /// The run page's `immediate_exit`. While it's nonzero, a dispatch returns
    /// [`DispatchOutcome::Cancelled`] without running the VP. Any thread or signal handler may set
    /// it at any time; hvdrv never clears it, so the VMM clears it before it dispatches again.
    pub fn immediate_exit(&self) -> &AtomicU8 {
        // SAFETY: The device keeps the run page mapped while the VP lives, and while the VP is
        // shared, only atomics access `immediate_exit` (the device's too, as `Device` requires),
        // a byte, which is `AtomicU8`'s layout.
        unsafe { AtomicU8::from_ptr(&raw mut (*self.run_page.as_ptr()).control.immediate_exit) }
    }

    /// The run page. When a dispatch ends with an exit, it holds the exit's message and the VP's
    /// registers; the VMM completes the exit there, and requests injections and windows. In stage
    /// B, the control page's deadline, `armed`, and wake set are hv's and hvdrv's, not the VMM's:
    /// it leaves them alone, and doesn't save or restore them.
    pub fn run_page(&mut self) -> &mut RunPage {
        // SAFETY: The device keeps the run page mapped while the VP lives, and writes it only
        // during the VP's ioctls (`Device`), which the `&self` methods make: `&mut self` excludes
        // them.
        unsafe { self.run_page.as_mut() }
    }

    /// The message of the exit that ended the last dispatch, by type.
    pub fn exit(&mut self) -> Exit<'_> {
        Exit::decode(&self.run_page().control.message)
    }

    /// Runs the VP on the calling thread until it exits to the VMM, or until `immediate_exit` or
    /// a signal cancels the run (docs/hvdrv.md, "VPs and the run loop"). In a stage B partition, a
    /// VP that hv reports halted doesn't end the run either: hvdrv sleeps until a wake, such as an
    /// interrupt for the VP, and dispatches it again, so only an exit, `immediate_exit`, or a
    /// signal returns. Meanwhile the calls that need the VP idle, its registers and state among
    /// them, fail with `EBUSY`. While any of the root's cores has two threads online, a thread
    /// without the partition's core-scheduling cookie gets `EPERM` (`Hv::create_partition`).
    pub fn dispatch(&self) -> Result<DispatchOutcome> {
        let mut arg = self.arg();
        // SAFETY: Only `immediate_exit`'s atomic references the run page while the VP is shared.
        match unsafe { self.device.ioctl(Ioctl::RunVp(&mut arg)) } {
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {
                Ok(DispatchOutcome::Cancelled)
            }
            result => Error::check("RUN_VP", result, arg.status).map(|()| DispatchOutcome::Exit),
        }
    }

    fn arg(&self) -> uapi::Vp {
        uapi::Vp {
            partition: self.partition.0,
            vp: self.index.0,
            ..Default::default()
        }
    }

    /// Reads registers, which the TLFS names, or hv for its own (docs/abi.md, "Registers"), into
    /// `values`, in order: up to [`GET_REGISTERS_MAX`] at a time. A read sees the register page's
    /// dirty fields in place of hv's copy.
    pub fn get_registers(&self, names: &[RegisterName], values: &mut [u128]) -> Result<()> {
        const NAME: &str = "GET_VP_REGISTERS";
        #[repr(C)]
        struct Input {
            header: VpRegistersHeader,
            names: [RegisterName; GET_REGISTERS_MAX as usize],
        }
        // SAFETY: A header and register names, which hv-abi lays out without padding.
        unsafe impl Plain for Input {}

        let count = names.len();
        if count != values.len() || count > GET_REGISTERS_MAX as usize {
            return Err(Error::io(NAME, io::ErrorKind::InvalidInput.into()));
        }
        let mut input = Input {
            header: self.registers_header(count),
            names: [RegisterName(0); GET_REGISTERS_MAX as usize],
        };
        input.names[..count].copy_from_slice(names);
        let input = &bytes(&input)[..size_of::<VpRegistersHeader>() + size_of_val(names)];
        let mut output = [0u128; GET_REGISTERS_MAX as usize];
        let output_bytes = &mut bytes_mut(&mut output)[..size_of_val(values)];
        let code = CallCode::GET_VP_REGISTERS;
        // SAFETY: Reading registers changes no state.
        unsafe { hvcall::hvcall(&*self.device, NAME, code, input, output_bytes) }?;
        values.copy_from_slice(&output[..count]);
        Ok(())
    }

    /// Writes registers, all or none: up to [`SET_REGISTERS_MAX`] at a time. hv checks each value
    /// on its own, and `dispatch` checks them together. A stage B partition's VPs take the values
    /// in their order instead, each against the state that the earlier ones leave, so a VMM that
    /// restores a VP orders them as docs/abi.md says ("Stage B"): the pending interruption before
    /// hv's PIC origin, for one.
    pub fn set_registers(&self, names: &[RegisterName], values: &[u128]) -> Result<()> {
        const NAME: &str = "SET_VP_REGISTERS";
        #[repr(C)]
        struct Input {
            header: VpRegistersHeader,
            entries: [RegisterAssoc; SET_REGISTERS_MAX as usize],
        }
        // SAFETY: A 16-byte header and 16-byte-aligned entries, which hv-abi lays out without
        // padding.
        unsafe impl Plain for Input {}

        let count = names.len();
        if count != values.len() || count > SET_REGISTERS_MAX as usize {
            return Err(Error::io(NAME, io::ErrorKind::InvalidInput.into()));
        }
        let empty = RegisterAssoc {
            name: RegisterName(0),
            reserved: [0; 3],
            value: 0,
        };
        let mut input = Input {
            header: self.registers_header(count),
            entries: [empty; SET_REGISTERS_MAX as usize],
        };
        for (entry, (&name, &value)) in input.entries.iter_mut().zip(names.iter().zip(values)) {
            (entry.name, entry.value) = (name, value);
        }
        let size = size_of::<VpRegistersHeader>() + count * size_of::<RegisterAssoc>();
        let code = CallCode::SET_VP_REGISTERS;
        // SAFETY: `&self` keeps Rust's references off the run page, which hv rewrites.
        unsafe { hvcall::hvcall(&*self.device, NAME, code, &bytes(&input)[..size], &mut []) }
    }

    fn registers_header(&self, count: usize) -> VpRegistersHeader {
        VpRegistersHeader {
            partition: self.partition,
            vp: self.index,
            count: count as u32,
        }
    }

    /// Copies the VP's `state`, such as its XSAVE state, into `buffer`, and returns its size. A
    /// buffer that's too small fails with `INSUFFICIENT_BUFFER`; [`Vp::state_size`] tells how large
    /// it must be.
    pub fn get_state(&self, state: StateType, buffer: &mut [u8]) -> Result<usize> {
        let mut arg = self.state_arg(state, buffer.as_mut_ptr(), buffer.len());
        // SAFETY: hvdrv writes up to the buffer's size, and reading state changes none.
        let result = unsafe { self.device.ioctl(Ioctl::GetVpState(&mut arg)) };
        Error::check("GET_VP_STATE", result, arg.status)?;
        // hvdrv refuses a buffer that the state doesn't fit; a size above the buffer's would mean
        // that only part of the state was copied, which this mustn't return as the whole.
        if arg.size > buffer.len() as u64 {
            let short = Err(io::ErrorKind::StorageFull.into());
            Error::check("GET_VP_STATE", short, Status::INSUFFICIENT_BUFFER.0)?;
        }
        Ok(arg.size as usize)
    }

    /// The size of the VP's `state`: the buffer that [`Vp::get_state`] needs for it.
    pub fn state_size(&self, state: StateType) -> Result<usize> {
        let mut arg = self.state_arg(state, ptr::null_mut(), 0);
        // SAFETY: hvdrv writes nothing to an empty buffer.
        let result = unsafe { self.device.ioctl(Ioctl::GetVpState(&mut arg)) };
        // hvdrv reports the state's size even when the buffer is too small for it.
        match Error::check("GET_VP_STATE", result, arg.status) {
            Err(error) if error.status() != Some(Status::INSUFFICIENT_BUFFER) => Err(error),
            _ => Ok(arg.size as usize),
        }
    }

    /// Sets the VP's `state` from `data`.
    pub fn set_state(&self, state: StateType, data: &[u8]) -> Result<()> {
        let mut arg = self.state_arg(state, data.as_ptr().cast_mut(), data.len());
        // SAFETY: hvdrv only reads `data`, and `&self` keeps Rust's references off the run page,
        // which hv rewrites.
        let result = unsafe { self.device.ioctl(Ioctl::SetVpState(&mut arg)) };
        Error::check("SET_VP_STATE", result, arg.status)
    }

    /// Stage B: the VP's local APIC registers, the [`StateType::APIC`] state. Fails with
    /// `FEATURE_UNAVAILABLE` in a stage A partition.
    pub fn apic_state(&self) -> Result<InterruptControllerState> {
        let mut state = InterruptControllerState::default();
        let size = self.get_state(StateType::APIC, bytes_mut(&mut state))?;
        // hv-abi fixes the state's size; a smaller one would leave fields unread.
        let expected = size_of::<InterruptControllerState>();
        if size != expected {
            let message = format!("the APIC state has {size} bytes, not {expected}");
            let error = io::Error::new(io::ErrorKind::InvalidData, message);
            return Err(Error::io("GET_VP_STATE", error));
        }
        Ok(state)
    }

    /// Stage B: sets the VP's local APIC registers. hv checks them against the VP's APIC mode, so
    /// the VMM sets `RegisterName::APIC_BASE` first (docs/abi.md, "Stage B").
    pub fn set_apic_state(&self, state: &InterruptControllerState) -> Result<()> {
        self.set_state(StateType::APIC, bytes(state))
    }

    fn state_arg(&self, state: StateType, buffer: *mut u8, size: usize) -> uapi::VpState {
        uapi::VpState {
            partition: self.partition.0,
            buffer: buffer as u64,
            size: size as u64,
            vp: self.index.0,
            state: state.0,
            ..Default::default()
        }
    }
}

impl Drop for Vp {
    fn drop(&mut self) {
        delete(&*self.device, self.partition, self.index);
        // SAFETY: The run page is the VP's mapping, which nothing references once the VP goes.
        unsafe { self.device.unmap_run_page(self.run_page) };
    }
}

/// Deletes a VP, which fails only if hvdrv tore its partition down already.
fn delete(device: &dyn Device, partition: PartitionId, index: VpIndex) {
    let mut arg = uapi::Vp {
        partition: partition.0,
        vp: index.0,
        ..Default::default()
    };
    // SAFETY: DELETE_VP's argument names no memory.
    let _ = unsafe { device.ioctl(Ioctl::DeleteVp(&mut arg)) };
}
