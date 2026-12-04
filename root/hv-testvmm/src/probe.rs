// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The GPA probes (`--probe`; docs/PLAN.md section 9.4, `child-tests`, `isolation-negative`):
//! the payload, probe-payload (tests/probe-payload), reads and writes guest-physical addresses
//! above its memory, in [`PROBES`], where hv maps nothing for its partition, whatever other
//! partitions map at the same addresses. Each access must exit to the VMM as one to an unmapped
//! page, which hv-testvmm completes as it would a device's: it answers a read with [`ANSWER`] XOR
//! the address, and skips a write. A read that reached memory gets that memory's word instead,
//! which the payload reports. The VMM takes only the payload's own probe instructions, at the
//! address in their RDI, so an exit that hv reports for another address, or for another access,
//! fails the run.

use std::io::Write;
use std::ops::Range;

use anyhow::{Context, Result, bail, ensure};
use libhv::hv_abi::message::{AccessType, ExecutionState, MemoryIntercept, MessageType};
use libhv::hv_abi::run_page::RegisterPage;
use libhv::{DispatchOutcome, Exit, Vp};

use crate::{TestVm, complete, unexpected};

/// Where the payload's probes may reach: from the end of its memory, at most 16 MiB, to the end of
/// the GiB that its page tables map.
pub const PROBES: Range<u64> = 16 << 20..1 << 30;
/// What a probe's read gets, XORed with its address (probe-payload's `ANSWER`).
pub const ANSWER: u64 = 0x5052_4f42_4500_0000;
/// The payload's probes: `mov rax, [rdi]` and `mov [rdi], rax`.
const READ: [u8; 3] = [0x48, 0x8b, 0x07];
const WRITE: [u8; 3] = [0x48, 0x89, 0x07];
/// RDI's index in the register page's general-purpose registers.
const RDI: usize = 7;

impl TestVm {
    /// Runs probe-payload, with its console output to `console`, and returns its exit status,
    /// after which the console gets a summary line with the probes that exited. Fails on an exit
    /// for an unmapped page that isn't a probe of an address in [`PROBES`], and if the payload
    /// exits with status 0 without a probe, or with reads and writes that don't pair up. The VM's
    /// memory must end at or below the probes' start.
    pub fn run_probes(&mut self, console: &mut impl Write) -> Result<u8> {
        let size = self.memory.layout.size() as u64;
        ensure!(
            size <= PROBES.start,
            "the probes, from {:#x}, need at most {} MiB of memory",
            PROBES.start,
            PROBES.start >> 20
        );
        let (mut reads, mut writes) = (0_u64, 0_u64);
        loop {
            if self.vp.dispatch()? == DispatchOutcome::Cancelled {
                continue;
            }
            let probe = match self.vp.exit() {
                Exit::IoPort(io) => Err(*io),
                Exit::Memory(MessageType::UNMAPPED_GPA, memory) => Ok(*memory),
                exit => bail!(unexpected(exit)),
            };
            match probe {
                Ok(memory) => {
                    if answer(&mut self.vp, &memory)? {
                        reads += 1;
                    } else {
                        writes += 1;
                    }
                }
                Err(io) => {
                    let Some(status) = complete(&mut self.vp, &io, console)? else {
                        continue;
                    };
                    writeln!(
                        console,
                        "hv-testvmm: probes: {reads} reads and {writes} writes of unmapped GPAs \
                         exited"
                    )
                    .context("failed to write the console")?;
                    if status == 0 && (reads == 0 || reads != writes) {
                        bail!(
                            "the payload exited with status 0 after {reads} reads, {writes} writes"
                        );
                    }
                    return Ok(status);
                }
            }
        }
    }
}

/// Completes the payload's probe that `memory` reports, and returns whether it reads: a read gets
/// [`ANSWER`] XOR the address in RAX, and the VP goes past the probe.
fn answer(vp: &mut Vp, memory: &MemoryIntercept) -> Result<bool> {
    let gpa = memory.gpa;
    ensure!(
        PROBES.contains(&gpa),
        "the payload accessed GPA {gpa:#x}, which isn't mapped, outside the probes' range"
    );
    ensure!(
        memory.header.execution_state.0 & ExecutionState::INTERRUPTION_PENDING == 0,
        "the payload's access to GPA {gpa:#x} came during an event's delivery"
    );
    let count = usize::from(memory.instruction_byte_count).min(memory.instruction_bytes.len());
    let bytes = &memory.instruction_bytes[..count];
    let read = match memory.header.access_type {
        AccessType::READ if bytes.starts_with(&READ) => true,
        AccessType::WRITE if bytes.starts_with(&WRITE) => false,
        access => bail!(
            "the payload's access {} to GPA {gpa:#x} isn't a probe: {bytes:02x?}",
            access.0
        ),
    };
    let registers = &mut vp.run_page().registers;
    let rdi = registers.gp[RDI];
    ensure!(
        rdi == gpa,
        "hv reported GPA {gpa:#x} for the payload's probe of {rdi:#x}"
    );
    if read {
        registers.gp[0] = ANSWER ^ gpa;
        registers.dirty |= RegisterPage::DIRTY_GENERAL_PURPOSE;
    }
    // Both probes are 3 bytes long.
    registers.rip = memory.header.rip + READ.len() as u64;
    registers.dirty |= RegisterPage::DIRTY_INSTRUCTION_POINTER;
    Ok(read)
}
