// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-testvmm runs a flat test payload in a child partition of hv's, for bring-up tests (PLAN.md
//! §4.9). The payload is a flat image that runs from its first byte, at 1 MiB, on one VP in 64-bit
//! mode with interrupts off, identity-mapped memory, and the stack at the top of memory. It
//! prints by writing bytes to port 0xE9, and ends by writing its exit status to port 0xF4, or by
//! resetting its machine through port 0xCF9, for which hv-testvmm exits with [`RESET_STATUS`].
//! Under the map stress ([`TestVm::run_map_stress`]), another thread unmaps and maps back guest
//! pages while it runs; under the GPA probes ([`TestVm::run_probes`]), the VMM answers its accesses
//! to addresses above its memory, where hv must map nothing.

mod bench;
mod cpus;
mod map_bench;
mod probe;
mod setup;
mod stress;

use std::alloc::{self, Layout};
use std::io::Write;
use std::ptr::{self, NonNull};

use anyhow::{Context, Result, bail, ensure};
use libhv::hv_abi::message::{AccessType, IoPortIntercept};
use libhv::hv_abi::run_page::RegisterPage;
use libhv::{DispatchOutcome, Exit, Hv, MapFlags, Partition, Vp};

pub use bench::{BENCH_MMIO, BENCH_PORT, RoundTrips, report};
pub use map_bench::{MAP_ROUNDS, bench_map};
pub use probe::{ANSWER, PROBES, probes};
pub use setup::PAYLOAD;
pub use stress::{
    ASKED, FLUSH_GPA, HELD, LATE, READY_PORT, STALE_ANSWER, STALE_FLAG, STALE_PORT, STOP, WINDOW,
    WINDOW_PAGES,
};

/// The console port: the payload prints the bytes that it writes to it.
pub const CONSOLE_PORT: u16 = 0xe9;
/// The exit port: the payload ends by writing its exit status to it.
pub const EXIT_PORT: u16 = 0xf4;
/// The reset control register, as on Intel's chipsets and QEMU's q35: a byte with RST_CPU (bit 2)
/// resets the machine, as Linux's `reboot=pci` writes it, and others only select the reset's kind.
pub const RESET_PORT: u16 = 0xcf9;
/// RST_CPU, in the reset control register.
const RST_CPU: u64 = 1 << 2;
/// The status with which hv-testvmm exits when the payload resets its machine: OpenVMM's under
/// hvctl, whose service restarts the partition on it where the manifest asks (docs/hvctl.md). So no
/// payload ends with it as its own status.
pub const RESET_STATUS: u8 = 3;
/// The room that a payload leaves for its stack, at least.
const STACK: u64 = 64 << 10;
/// The alignment of a VM's memory, so that hvdrv can map its huge pages as large pages.
const LARGE_PAGE: usize = 2 << 20;

/// A payload's VM. Its fields drop in order, so the partition goes before the memory that it maps.
pub struct TestVm {
    vp: Vp,
    partition: Partition,
    window: Option<stress::Window>,
    memory: Memory,
}

impl TestVm {
    /// Builds the VM: `memory_mib` MiB of memory with `payload` loaded, and its VP ready to run.
    pub fn new(hv: &Hv, memory_mib: u64, payload: &[u8]) -> Result<Self> {
        Self::build(hv, memory_mib, payload, false)
    }

    /// Builds the VM as [`TestVm::new`] does, with the map stress's window mapped too, page by
    /// page, for [`TestVm::run_map_stress`].
    pub fn with_window(hv: &Hv, memory_mib: u64, payload: &[u8]) -> Result<Self> {
        Self::build(hv, memory_mib, payload, true)
    }

    fn build(hv: &Hv, memory_mib: u64, payload: &[u8], window: bool) -> Result<Self> {
        ensure!(
            (2..=setup::MAX_MEMORY >> 20).contains(&memory_mib),
            "the memory must be 2 to 4096 MiB"
        );
        let size = memory_mib << 20;
        ensure!(
            PAYLOAD + payload.len() as u64 + STACK <= size,
            "a payload of {} bytes doesn't fit in {memory_mib} MiB",
            payload.len()
        );
        ensure!(
            !window || size <= WINDOW,
            "the map stress's window, at {WINDOW:#x}, needs at most {} MiB of memory",
            WINDOW >> 20
        );
        let mut memory = Memory::new(size as usize, LARGE_PAGE)?;
        let bytes = memory.as_mut_slice();
        setup::write_tables(bytes);
        bytes[PAYLOAD as usize..][..payload.len()].copy_from_slice(payload);
        // The window, like the memory, comes before the partition, which goes first on every
        // return, an error's included.
        let window = window.then(stress::Window::new).transpose()?;
        let cpuid = setup::cpuid(hv)?;
        let partition = hv.create_partition()?;
        let flags = MapFlags {
            writable: true,
            executable: true,
        };
        // SAFETY: The memory outlives the partition, and nothing references it from now on.
        unsafe { partition.map_gpa_range(memory.ptr.as_ptr(), size as usize, 0, flags) }?;
        if let Some(window) = &window {
            window.map(&partition)?;
        }
        let vp = partition.create_vp(0)?;
        // hv checks the registers against the VP's CPUID features.
        vp.set_cpuid(&cpuid)?;
        let (names, values): (Vec<_>, Vec<_>) = setup::registers(size).into_iter().unzip();
        vp.set_registers(&names, &values)?;
        partition.finalize()?;
        Ok(Self {
            vp,
            partition,
            window,
            memory,
        })
    }

    /// Runs the payload, with its console output to `console`, until it writes its exit status,
    /// which this returns.
    pub fn run(&mut self, console: &mut impl Write) -> Result<u8> {
        loop {
            if self.vp.dispatch()? == DispatchOutcome::Cancelled {
                continue;
            }
            let io = match self.vp.exit() {
                Exit::IoPort(io) => *io,
                exit => bail!(unexpected(exit)),
            };
            if let Some(status) = complete(&mut self.vp, &io, console)? {
                return Ok(status);
            }
        }
    }
}

/// Why the payload's exit ends its run.
fn unexpected(exit: Exit<'_>) -> String {
    match exit {
        Exit::Halt(_) => "the payload halted before it wrote its exit status".into(),
        Exit::UnrecoverableException(_) => "the payload's VP triple-faulted".into(),
        exit => format!("the payload exited unexpectedly: {exit:?}"),
    }
}

/// Completes VP `vp`'s port write, and returns the exit status if the payload wrote it, or
/// [`RESET_STATUS`] if it reset its machine, once the console has the payload's output.
fn complete(vp: &mut Vp, io: &IoPortIntercept, console: &mut impl Write) -> Result<Option<u8>> {
    let size = check_out(io)?;
    let port = io.port;
    match port {
        CONSOLE_PORT => {
            let bytes = &io.rax.to_le_bytes()[..size.into()];
            console
                .write_all(bytes)
                .context("failed to write the console")?;
        }
        EXIT_PORT => {
            console.flush().context("failed to write the console")?;
            return Ok(Some(io.rax as u8));
        }
        RESET_PORT if size == 1 && io.rax & RST_CPU != 0 => {
            console.flush().context("failed to write the console")?;
            return Ok(Some(RESET_STATUS));
        }
        RESET_PORT if size == 1 => {}
        _ => bail!("the payload wrote to port {port:#x}"),
    }
    skip(vp, io);
    Ok(None)
}

/// Moves VP `vp` past the port access `io`.
fn skip(vp: &mut Vp, io: &IoPortIntercept) {
    let registers = &mut vp.run_page().registers;
    registers.rip = io.header.rip + u64::from(io.header.instruction_length_and_cr8 & 0xf);
    registers.dirty |= RegisterPage::DIRTY_INSTRUCTION_POINTER;
}

/// Checks that `io` is an `OUT` of a register, and returns its size in bytes.
fn check_out(io: &IoPortIntercept) -> Result<u8> {
    let (size, string) = (io.access_info & 0b111, io.access_info & 0b1000 != 0);
    if io.header.access_type != AccessType::WRITE || string {
        bail!(
            "the payload accessed port {:#x} other than with OUT",
            io.port
        );
    }
    Ok(size)
}

/// A VM's memory: zeroed and anonymous.
struct Memory {
    ptr: NonNull<u8>,
    layout: Layout,
}

// SAFETY: A `Memory` owns its allocation, as a `Box<[u8]>` does, and gives access to it only
// through `&mut self`; once the guest has it, only raw pointers, which need `unsafe`, reach it.
unsafe impl Send for Memory {}
// SAFETY: As for `Send`: a `&Memory` reads only the allocation's address and layout.
unsafe impl Sync for Memory {}

impl Memory {
    /// `size` bytes, a multiple of `align`, aligned to it.
    fn new(size: usize, align: usize) -> Result<Self> {
        let layout = Layout::from_size_align(size, align)?;
        // SAFETY: The layout isn't zero-sized.
        let ptr = unsafe { alloc::alloc_zeroed(layout) };
        let ptr = NonNull::new(ptr).context("failed to allocate the VM's memory")?;
        Ok(Self { ptr, layout })
    }

    /// The memory, to set it up before it's mapped to the guest.
    fn as_mut_slice(&mut self) -> &mut [u8] {
        // SAFETY: The memory is allocated and initialized, and `&mut self` makes this its only
        // reference.
        unsafe { std::slice::from_raw_parts_mut(self.ptr.as_ptr(), self.layout.size()) }
    }

    fn size(&self) -> u64 {
        self.layout.size() as u64
    }

    /// Copies the bytes at guest address `gpa` to `bytes`, if the memory holds them all. The guest
    /// may write the memory, so this copies them out rather than lending them.
    fn read(&mut self, gpa: u64, bytes: &mut [u8]) -> bool {
        let start = usize::try_from(gpa).ok();
        let end = start.and_then(|start| start.checked_add(bytes.len()));
        let (Some(start), Some(end)) = (start, end) else {
            return false;
        };
        if end > self.layout.size() {
            return false;
        }
        // SAFETY: The range is inside the memory, which `bytes`, the caller's, doesn't overlap.
        unsafe {
            let from = self.ptr.as_ptr().add(start);
            ptr::copy_nonoverlapping(from, bytes.as_mut_ptr(), bytes.len());
        }
        true
    }
}

impl Drop for Memory {
    fn drop(&mut self) {
        // SAFETY: The memory was allocated with this layout.
        unsafe { alloc::dealloc(self.ptr.as_ptr(), self.layout) };
    }
}
