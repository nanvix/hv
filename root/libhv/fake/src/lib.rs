// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A fake of hvdrv's `/dev/hv`, and of hv behind it, for the tests of libhv and of its users. It
//! implements libhv's [`Device`] in memory, as hvdrv and hv behave (docs/hvdrv.md, docs/abi.md),
//! and the tests set what it reports, which request fails, and what the VPs' runs do.

mod hvcall;
mod partition;
mod registers;
mod vp;

use std::collections::BTreeMap;
use std::io;
use std::ptr::{self, NonNull};
use std::slice;
use std::sync::atomic::{AtomicU8, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};

use libhv::hv_abi::diag::{ExitStats, FrameStats};
use libhv::hv_abi::discovery::{FastPaths, Features};
use libhv::hv_abi::event::InterruptType;
use libhv::hv_abi::hypercall::Status;
use libhv::hv_abi::partition::CreatePartitionInput;
use libhv::hv_abi::policy::{CpuidEntry, CpuidResult, MsrRange, TlfsCallCode};
use libhv::hv_abi::register::RegisterName;
use libhv::hv_abi::vp::WakeSet;
use libhv::uapi;
use libhv::{Device, Ioctl, RunPage};

pub use partition::{Mapping, VirtualInterruptCall};
pub use vp::{Payload, RunView, message};

use crate::registers::HOST_TSC;

/// The fake device. Its clones share their state, so a test keeps one to look into what libhv
/// did with another.
#[derive(Clone)]
pub struct FakeHv {
    state: Arc<Mutex<State>>,
}

struct State {
    info: uapi::Info,
    /// How the next request fails, if the test asked for that.
    failure: Option<(io::ErrorKind, Status)>,
    partitions: BTreeMap<u64, partition::Partition>,
    next_partition: u64,
    /// The VPs' run pages, by their `mmap` offsets.
    run_pages: BTreeMap<u64, vp::RunPagePtr>,
    mapped_run_pages: usize,
    /// hv's log: every byte logged, by position.
    log: Vec<u8>,
    /// The position of the oldest byte that hv's ring keeps.
    log_oldest: u64,
    /// What the CPU's CPUID reports, by leaf and subleaf, or zeros: `GET_SUPPORTED_CPUID` answers
    /// what hv makes of it.
    host_cpuid: BTreeMap<(u32, u32), [u32; 4]>,
    /// hv's VM exits by basic exit reason, which `STATS` reports for its exits scope.
    exits: ExitStats,
    /// hv's census of its frames, which `STATS` reports for its frames scope.
    frames: FrameStats,
    /// hv's Hyper-V enlightenment fast paths: none, as in v0, unless a test gives it some.
    fast_paths: FastPaths,
}

impl FakeHv {
    /// A device of hvdrv's current interface version that reports hv-abi v0, 256 VPs a partition,
    /// 48-bit guest addresses, at most 256 partitions with the root, a TSC at 1 GHz, and no fast
    /// paths.
    pub fn new() -> Self {
        let info = uapi::Info {
            version: uapi::VERSION,
            max_vps: 256,
            gpa_width: 48,
            max_partitions: 256,
            tsc_frequency: 1_000_000_000,
            ..Default::default()
        };
        let state = State {
            info,
            failure: None,
            partitions: BTreeMap::new(),
            next_partition: 1,
            run_pages: BTreeMap::new(),
            mapped_run_pages: 0,
            log: Vec::new(),
            log_oldest: 0,
            host_cpuid: BTreeMap::new(),
            exits: ExitStats::default(),
            frames: FrameStats::default(),
            fast_paths: FastPaths::default(),
        };
        Self {
            state: Arc::new(Mutex::new(state)),
        }
    }

    pub fn set_info(&self, info: uapi::Info) {
        self.state().info = info;
    }

    /// Makes the next request fail with `kind`, and with hv's `status` unless it's `SUCCESS`.
    pub fn fail_next(&self, kind: io::ErrorKind, status: Status) {
        self.state().failure = Some((kind, status));
    }

    /// The device's partitions.
    pub fn partitions(&self) -> Vec<u64> {
        self.state().partitions.keys().copied().collect()
    }

    pub fn is_finalized(&self, partition: u64) -> bool {
        self.state().partitions[&partition].finalized
    }

    /// The partition's memory, by guest-physical address.
    pub fn mappings(&self, partition: u64) -> Vec<Mapping> {
        self.state().partitions[&partition].mappings.clone()
    }

    /// The ranges that the partition's `UNMAP_GPA` calls unmapped, in order: guest-physical
    /// address and size.
    pub fn unmaps(&self, partition: u64) -> Vec<(u64, u64)> {
        self.state().partitions[&partition].unmaps.clone()
    }

    /// The partition's VPs.
    pub fn vps(&self, partition: u64) -> Vec<u32> {
        self.state().partitions[&partition]
            .vps
            .keys()
            .copied()
            .collect()
    }

    /// How many run pages are mapped.
    pub fn mapped_run_pages(&self) -> usize {
        self.state().mapped_run_pages
    }

    /// Appends `text` to hv's log.
    pub fn log(&self, text: &str) {
        self.state().log.extend_from_slice(text.as_bytes());
    }

    /// Makes hv's ring overwrite the log's oldest `bytes`, at most all that the log holds.
    pub fn overwrite_log(&self, bytes: u64) {
        let mut state = self.state();
        let end = state.log.len() as u64;
        state.log_oldest = state.log_oldest.saturating_add(bytes).min(end);
    }

    /// Makes hv report `exits` as the VM exits that it has taken.
    pub fn set_exit_stats(&self, exits: ExitStats) {
        self.state().exits = exits;
    }

    /// Makes hv report `frames` as the census of its frames.
    pub fn set_frame_stats(&self, frames: FrameStats) {
        self.state().frames = frames;
    }

    /// Makes the CPU report `registers` (EAX, EBX, ECX, EDX) for CPUID at the leaf and subleaf.
    /// `GET_SUPPORTED_CPUID` answers what hv makes of it, as docs/abi.md's "Policy" says:
    /// - the features among those that hv offers a child (hv-abi's `child_features`);
    /// - leaf 0Dh's XSAVE layout for the components that a child may enable;
    /// - leaf 8000_0008h's address widths;
    /// - and zeros elsewhere: the vendor, the highest leaves, the signature, the topology, and the
    ///   caches are the VMM's to set.
    pub fn set_supported_cpuid(&self, leaf: u32, subleaf: u32, registers: [u32; 4]) {
        self.state().host_cpuid.insert((leaf, subleaf), registers);
    }

    /// The VP's CPUID table, by leaf, subleaf, and flags.
    pub fn cpuid(&self, partition: u64, vp: u32) -> Vec<CpuidEntry> {
        let state = self.state();
        let table = &state.partitions[&partition].vps[&vp].cpuid;
        let entry = |(&(leaf, subleaf, flags), &[eax, ebx, ecx, edx]): (_, &[u32; 4])| CpuidEntry {
            leaf,
            subleaf,
            flags,
            result: CpuidResult { eax, ebx, ecx, edx },
            reserved: 0,
        };
        table.iter().map(entry).collect()
    }

    /// The partition's MSR policy.
    pub fn msr_policy(&self, partition: u64) -> Vec<MsrRange> {
        self.state().partitions[&partition].msr_policy.clone()
    }

    /// Gives hv the fast paths in `paths` (docs/abi.md, "Enlightenment fast paths"), which
    /// `GET_INFO_EX` then reports: `SET_HYPERCALL_POLICY`, which an hv without fast paths doesn't
    /// know, takes their TLFS hypercalls, and `SET_MSR_POLICY` their synthetic MSRs.
    pub fn set_fast_paths(&self, paths: FastPaths) {
        self.state().fast_paths = paths;
    }

    /// The partition's hypercall policy.
    pub fn hypercall_policy(&self, partition: u64) -> Vec<TlfsCallCode> {
        self.state().partitions[&partition].hypercall_policy.clone()
    }

    /// The events asserted for the VP, in order: their types and vectors.
    pub fn interrupts(&self, partition: u64, vp: u32) -> Vec<(InterruptType, u32)> {
        self.state().partitions[&partition].vps[&vp]
            .interrupts
            .clone()
    }

    /// Stage B: the destination-based interrupts asserted for the partition, in order.
    pub fn virtual_interrupts(&self, partition: u64) -> Vec<VirtualInterruptCall> {
        self.state().partitions[&partition]
            .virtual_interrupts
            .clone()
    }

    /// Stage B: the wake set for a matched destination, or `None` to simulate no match.
    pub fn set_wake_set(&self, partition: u64, wake: impl Into<Option<WakeSet>>) {
        self.state()
            .partitions
            .get_mut(&partition)
            .expect("no such partition")
            .wake = wake.into();
    }

    /// hv's copy of a register of the VP's: as libhv last set it, or as an exit left it, or zero.
    /// The TSC reads as `GET_VP_REGISTERS` reads it: the host's, plus the partition's offset.
    pub fn register(&self, partition: u64, vp: u32, name: u32) -> u128 {
        let state = self.state();
        let partition = &state.partitions[&partition];
        let vp = &partition.vps[&vp];
        match name {
            _ if name == RegisterName::TSC.0 => HOST_TSC.wrapping_add(partition.tsc_offset).into(),
            _ => vp.register(name),
        }
    }

    /// Reads the partition's memory at `gpa` into `buffer`, through the mapping that covers it.
    pub fn read_guest(&self, partition: u64, gpa: u64, buffer: &mut [u8]) {
        let state = self.state();
        let end = gpa.checked_add(buffer.len() as u64);
        let mappings =
            (state.partitions.get(&partition)).map_or(&[][..], |p| p.mappings.as_slice());
        let covers = |m: &&Mapping| end.is_some_and(|end| m.gpa <= gpa && end <= m.gpa + m.size);
        let Some(mapping) = mappings.iter().find(covers).copied() else {
            // Without the lock, so that the fake stays usable while the test unwinds.
            drop(state);
            panic!("no mapping covers the range");
        };
        let address =
            ptr::with_exposed_provenance((mapping.user_address + gpa - mapping.gpa) as usize);
        // SAFETY: libhv's callers keep the memory that they map valid while it's mapped.
        buffer.copy_from_slice(unsafe { slice::from_raw_parts(address, buffer.len()) });
    }

    /// Makes a run of the VP, after the ones scripted before, do `run`: change the run page as
    /// hv does when the VP exits. A run that nothing scripts is cancelled, as a signal would.
    pub fn on_run(&self, partition: u64, vp: u32, run: impl FnOnce(RunView<'_>) + Send + 'static) {
        let mut state = self.state();
        let vp = state
            .partitions
            .get_mut(&partition)
            .and_then(|p| p.vps.get_mut(&vp));
        vp.expect("no such VP").runs.push_back(Box::new(run));
    }

    fn state(&self) -> MutexGuard<'_, State> {
        let poisoned = "a test panicked with the fake's state locked";
        self.state.lock().expect(poisoned)
    }
}

impl Default for FakeHv {
    fn default() -> Self {
        Self::new()
    }
}

impl State {
    /// The partition, if it's the device's.
    fn partition(&mut self, partition: u64) -> io::Result<&mut partition::Partition> {
        let missing = io::ErrorKind::NotFound;
        self.partitions.get_mut(&partition).ok_or(missing.into())
    }

    fn map_gpa(&mut self, arg: &mut uapi::MapGpa) -> io::Result<()> {
        // Overlapping memory stands for frames that another mapping, of any partition, holds.
        let (address, end) = (arg.user_address, arg.user_address.saturating_add(arg.size));
        let mapped = (self.partitions.values())
            .flat_map(|partition| &partition.mappings)
            .any(|m| m.user_address < end && address < m.user_address + m.size);
        let gpa_width = self.info.gpa_width;
        self.partition(arg.partition)?.map(arg, gpa_width, mapped)
    }

    fn create_vp(&mut self, arg: &mut uapi::CreateVp) -> io::Result<()> {
        let (max_vps, run_page) = (self.info.max_vps, vp::RunPagePtr::new());
        self.partition(arg.partition)?
            .create_vp(arg, max_vps, run_page)?;
        arg.run_page_offset = (self.run_pages.len() * uapi::RUN_PAGE_SIZE) as u64;
        self.run_pages.insert(arg.run_page_offset, run_page);
        Ok(())
    }

    /// Removes the VP, unless a thread runs it: hvdrv refuses to delete it then.
    fn delete_vp(&mut self, arg: &uapi::Vp) -> io::Result<Option<vp::Vp>> {
        let partition = self.partition(arg.partition)?;
        if partition.vp(arg.vp)?.is_running() {
            return Err(io::ErrorKind::ResourceBusy.into());
        }
        Ok(partition.vps.remove(&arg.vp))
    }
}

/// Fails a request with hv's `status`, and with hvdrv's `kind`.
fn fail(arg_status: &mut u16, kind: io::ErrorKind, status: Status) -> io::Result<()> {
    *arg_status = status.0;
    Err(kind.into())
}

/// The error of an ioctl that hvdrv's version doesn't know: ENOTTY on Linux, where hvdrv runs,
/// and an unsupported request where the fake runs without Linux's error numbers.
fn unknown_ioctl() -> io::Error {
    /// Linux's ENOTTY.
    const ENOTTY: i32 = 25;
    if cfg!(target_os = "linux") {
        io::Error::from_raw_os_error(ENOTTY)
    } else {
        io::ErrorKind::Unsupported.into()
    }
}

/// The `status` field of `ioctl`'s argument, if it has one.
fn status<'a>(ioctl: &'a mut Ioctl<'_>) -> Option<&'a mut u16> {
    match ioctl {
        Ioctl::GetInfo(_) | Ioctl::GetInfoEx(_) | Ioctl::DeletePartition(_) => None,
        Ioctl::CreatePartition(arg) => Some(&mut arg.status),
        Ioctl::FinalizePartition(arg) => Some(&mut arg.status),
        Ioctl::MapGpa(arg) => Some(&mut arg.status),
        Ioctl::UnmapGpa(arg) => Some(&mut arg.status),
        Ioctl::CreateVp(arg) => Some(&mut arg.status),
        Ioctl::DeleteVp(arg) | Ioctl::RunVp(arg) => Some(&mut arg.status),
        Ioctl::GetVpState(arg) | Ioctl::SetVpState(arg) => Some(&mut arg.status),
        Ioctl::Hvcall(arg) => Some(&mut arg.status),
    }
}

/// `RUN_VP`: does the VP's next run, without the state's lock, so that the run may use the fake.
fn run_vp(fake: &FakeHv, mut state: MutexGuard<'_, State>, arg: &mut uapi::Vp) -> io::Result<()> {
    let partition = state.partition(arg.partition)?;
    if !partition.finalized {
        let busy = io::ErrorKind::ResourceBusy;
        return fail(&mut arg.status, busy, Status::INVALID_PARTITION_STATE);
    }
    let vp = partition.vp(arg.vp)?;
    let _claim = vp.claim()?;
    let page = vp.run_page.0.as_ptr();
    // SAFETY: The run page stays allocated, and libhv accesses `immediate_exit` atomically.
    let immediate_exit = unsafe { AtomicU8::from_ptr(&raw mut (*page).control.immediate_exit) };
    if immediate_exit.load(Ordering::Relaxed) != 0 {
        return Err(io::ErrorKind::Interrupted.into());
    }
    // SAFETY: The claim keeps other requests off the register page, and libhv references none of
    // it during the request.
    unsafe { vp.check_dirty(&mut arg.status) }?;
    let Some(run) = vp.runs.pop_front() else {
        return Err(io::ErrorKind::Interrupted.into());
    };
    vp.dispatches += 1;
    // The dispatch takes the dirty fields, and the register page holds the VP's registers when it
    // exits, as the run then changes them.
    // SAFETY: As above.
    unsafe {
        vp.take_dirty();
        vp.write_page();
    }
    drop(state);
    // SAFETY: The run page stays allocated. The claim keeps other runs off it until this one
    // ends, and during the request libhv references only `immediate_exit`, which the view leaves
    // out.
    let view = unsafe {
        RunView {
            message: &mut (*page).control.message,
            registers: &mut (*page).registers,
        }
    };
    run(view);
    // The run ended with an exit for the VMM, and hv's copy of the registers is what the exit
    // left in the register page.
    let mut state = fake.state();
    let vps = state.partitions.get_mut(&arg.partition).map(|p| &mut p.vps);
    if let Some(vp) = vps.and_then(|vps| vps.get_mut(&arg.vp)) {
        vp.vmm_exits += 1;
        // SAFETY: As above.
        unsafe { vp.read_page() };
    }
    Ok(())
}

// SAFETY: The fake's run pages are allocated, zeroed, and never freed, and each VP has its own.
// The fake accesses one only during a request on its VP: a run, which reads `immediate_exit`
// atomically, or a call on the VP's registers or state, which no run overlaps. Its requests access
// only the memory that their arguments name.
unsafe impl Device for FakeHv {
    unsafe fn ioctl(&self, mut ioctl: Ioctl<'_>) -> io::Result<()> {
        let mut state = self.state();
        let failure = state.failure.take();
        // hvdrv writes the status of the hypercall that failed, and zero otherwise.
        if let Some(status) = status(&mut ioctl) {
            *status = failure.map_or(0, |(_, failed)| failed.0);
        }
        if let Some((kind, _)) = failure {
            return Err(kind.into());
        }
        match ioctl {
            Ioctl::GetInfo(info) => *info = state.info,
            Ioctl::GetInfoEx(extended) => {
                // hvdrv's version 0 doesn't know the ioctl.
                if state.info.version < 1 {
                    return Err(unknown_ioctl());
                }
                *extended = uapi::InfoEx {
                    fast_paths: state.fast_paths.0,
                    ..Default::default()
                };
            }
            Ioctl::CreatePartition(arg) => {
                // hvdrv takes stage B's flag from an hv that offers stage B, and no other flag.
                let apic = arg.flags == CreatePartitionInput::FLAG_APIC;
                let offered = state.info.features & Features::APIC.0 != 0;
                if arg.flags != 0 && !(apic && offered) {
                    return Err(io::ErrorKind::InvalidInput.into());
                }
                // hv holds the root and its children, at most `max_partitions` in all.
                let cap = state.info.max_partitions as usize;
                if cap != 0 && state.partitions.len() + 1 >= cap {
                    let full = io::ErrorKind::StorageFull;
                    return fail(&mut arg.status, full, Status::NO_RESOURCES);
                }
                arg.partition = state.next_partition;
                state.next_partition += 1;
                let partition = partition::Partition {
                    apic,
                    ..Default::default()
                };
                state.partitions.insert(arg.partition, partition);
            }
            // A VP or a partition takes its scripted runs along, which may own libhv's objects,
            // whose destructors make requests: the state's lock goes first.
            Ioctl::DeletePartition(partition) => {
                state.partition(*partition)?;
                let removed = state.partitions.remove(partition);
                drop(state);
                drop(removed);
            }
            Ioctl::FinalizePartition(arg) => state.partition(arg.partition)?.finalize(arg)?,
            Ioctl::MapGpa(arg) => state.map_gpa(arg)?,
            Ioctl::UnmapGpa(arg) => state.partition(arg.partition)?.unmap(arg)?,
            Ioctl::CreateVp(arg) => state.create_vp(arg)?,
            Ioctl::DeleteVp(arg) => {
                let removed = state.delete_vp(arg)?;
                drop(state);
                drop(removed);
            }
            Ioctl::RunVp(arg) => return run_vp(self, state, arg),
            Ioctl::GetVpState(arg) => {
                let partition = state.partition(arg.partition)?;
                let apic = partition.apic;
                let vp = partition.vp(arg.vp)?.idle()?;
                // SAFETY: The request is on the VP, which is idle.
                unsafe {
                    vp.check_dirty(&mut arg.status)?;
                    vp.get_state(arg, apic)?;
                }
            }
            Ioctl::SetVpState(arg) => {
                let partition = state.partition(arg.partition)?;
                let apic = partition.apic;
                let vp = partition.vp(arg.vp)?.idle()?;
                // SAFETY: As above.
                unsafe {
                    vp.check_dirty(&mut arg.status)?;
                    vp.set_state(arg, apic)?;
                }
            }
            Ioctl::Hvcall(arg) => hvcall::hvcall(&mut state, arg)?,
        }
        Ok(())
    }

    fn map_run_page(&self, offset: u64) -> io::Result<NonNull<RunPage>> {
        let mut state = self.state();
        let invalid = io::Error::from(io::ErrorKind::InvalidInput);
        let page = *state.run_pages.get(&offset).ok_or(invalid)?;
        state.mapped_run_pages += 1;
        Ok(page.0)
    }

    unsafe fn unmap_run_page(&self, _: NonNull<RunPage>) {
        self.state().mapped_run_pages -= 1;
    }
}
