// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-testvmm runs a flat test payload in a child partition of hv's, for bring-up tests (PLAN.md
//! §4.9). The payload is a flat image that runs from its first byte, at 1 MiB, on one VP in 64-bit
//! mode with interrupts off, identity-mapped memory, and the stack at the top of memory. It
//! prints by writing bytes to port 0xE9, and ends by writing its exit status to port 0xF4.

mod bench;
mod map_bench;
mod setup;

use std::alloc::{self, Layout};
use std::io::Write;
use std::ptr::{self, NonNull};

use anyhow::{Context, Result, bail, ensure};
use libhv::hv_abi::message::{AccessType, IoPortIntercept};
use libhv::hv_abi::run_page::RegisterPage;
use libhv::{DispatchOutcome, Exit, Hv, MapFlags, Partition, Vp};

pub use bench::{BENCH_MMIO, BENCH_PORT, RoundTrips, report};
pub use map_bench::{MAP_ROUNDS, bench_map};
pub use setup::PAYLOAD;

/// The console port: the payload prints the bytes that it writes to it.
pub const CONSOLE_PORT: u16 = 0xe9;
/// The exit port: the payload ends by writing its exit status to it.
pub const EXIT_PORT: u16 = 0xf4;
/// The room that a payload leaves for its stack, at least.
const STACK: u64 = 64 << 10;

/// A payload's VM. Its fields drop in order, so the partition goes before its memory.
pub struct TestVm {
    vp: Vp,
    _partition: Partition,
    memory: Memory,
}

impl TestVm {
    /// Builds the VM: `memory_mib` MiB of memory with `payload` loaded, and its VP ready to run.
    pub fn new(hv: &Hv, memory_mib: u64, payload: &[u8]) -> Result<Self> {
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
        let mut memory = Memory::new(size as usize)?;
        let bytes = memory.as_mut_slice();
        setup::write_tables(bytes);
        bytes[PAYLOAD as usize..][..payload.len()].copy_from_slice(payload);
        let cpuid = setup::cpuid(hv)?;
        let partition = hv.create_partition()?;
        let flags = MapFlags {
            writable: true,
            executable: true,
        };
        // SAFETY: The memory outlives the partition, and nothing references it from now on.
        unsafe { partition.map_gpa_range(memory.ptr.as_ptr(), size as usize, 0, flags) }?;
        let vp = partition.create_vp(0)?;
        // hv checks the registers against the VP's CPUID features.
        vp.set_cpuid(&cpuid)?;
        let (names, values): (Vec<_>, Vec<_>) = setup::registers(size).into_iter().unzip();
        vp.set_registers(&names, &values)?;
        partition.finalize()?;
        Ok(Self {
            vp,
            _partition: partition,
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
            if let Some(status) = self.handle_exit(console)? {
                return Ok(status);
            }
        }
    }

    /// Handles the exit in the VP's run page: completes a write to the console, or returns the
    /// exit status that the payload wrote; fails on any other exit.
    fn handle_exit(&mut self, console: &mut impl Write) -> Result<Option<u8>> {
        let io = match self.vp.exit() {
            Exit::IoPort(io) => *io,
            Exit::Halt(_) => bail!("the payload halted before it wrote its exit status"),
            Exit::UnrecoverableException(_) => bail!("the payload's VP triple-faulted"),
            exit => bail!("the payload exited unexpectedly: {exit:?}"),
        };
        let status = self.complete(&io, console)?;
        if status.is_some() {
            console.flush().context("failed to write the console")?;
        }
        Ok(status)
    }

    /// Completes a port write, and returns the exit status if the payload wrote it.
    fn complete(&mut self, io: &IoPortIntercept, console: &mut impl Write) -> Result<Option<u8>> {
        let size = check_out(io)?;
        let port = io.port;
        match port {
            CONSOLE_PORT => {
                let bytes = &io.rax.to_le_bytes()[..size.into()];
                console
                    .write_all(bytes)
                    .context("failed to write the console")?;
            }
            EXIT_PORT => return Ok(Some(io.rax as u8)),
            _ => bail!("the payload wrote to port {port:#x}"),
        }
        let length = io.header.instruction_length_and_cr8 & 0xf;
        self.resume_after(io.header.rip, length.into());
        Ok(None)
    }

    /// Resumes the VP past the `length` bytes of the instruction at `rip`.
    fn resume_after(&mut self, rip: u64, length: u64) {
        let registers = &mut self.vp.run_page().registers;
        registers.rip = rip + length;
        registers.dirty |= RegisterPage::DIRTY_INSTRUCTION_POINTER;
    }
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

/// A VM's memory: zeroed, anonymous, and 2 MiB aligned, so that hvdrv can map its huge pages as
/// large pages.
struct Memory {
    ptr: NonNull<u8>,
    layout: Layout,
}

impl Memory {
    fn new(size: usize) -> Result<Self> {
        let layout = Layout::from_size_align(size, 2 << 20)?;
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
    fn read(&self, gpa: u64, bytes: &mut [u8]) -> bool {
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
