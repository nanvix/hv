// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The GPA probes (`--probe`; docs/PLAN.md section 9.4, `child-tests`, `isolation-negative`):
//! the payload, probe-payload (tests/probe-payload), reads and then writes each of the
//! guest-physical addresses that [`probes`] lists, above its memory, where hv maps nothing for its
//! partition, whatever other partitions map at the same addresses. Each access must exit to the
//! VMM as one to an unmapped page, which hv-testvmm completes as it would a device's: it answers a
//! read with [`ANSWER`] XOR the address, and skips a write. A read that reached memory gets that
//! memory's word instead, which the payload reports. The VMM takes only the payload's own probe
//! instructions, each in turn, at the address in their RDI: an exit that hv reports for another
//! address or access, or a probe that doesn't exit, fails the run. It reads each probe's
//! instruction at RIP itself, as a device's emulator would, since hv may report fewer of the
//! instruction's bytes than its length, or none.

use std::io::Write;
use std::ops::Range;

use anyhow::{Context, Result, bail, ensure};
use libhv::hv_abi::message::{AccessType, ExecutionState, MemoryIntercept, MessageType};
use libhv::hv_abi::run_page::RegisterPage;
use libhv::{DispatchOutcome, Exit, Vp};

use crate::{Memory, TestVm, complete, unexpected};

/// Where the payload's probes reach: from the end of its memory, at most 16 MiB, to the end of the
/// GiB that its page tables map.
pub const PROBES: Range<u64> = 16 << 20..1 << 30;
/// What a probe's read gets, XORed with its address (probe-payload's `ANSWER`).
pub const ANSWER: u64 = 0x5052_4f42_4500_0000;
/// The payload's probes: `mov rax, [rdi]` and `mov [rdi], rax`.
const READ: [u8; 3] = [0x48, 0x8b, 0x07];
const WRITE: [u8; 3] = [0x48, 0x89, 0x07];
/// RDI's index in the register page's general-purpose registers.
const RDI: usize = 7;
const PAGE_SIZE: u64 = 0x1000;
const MIB: u64 = 1 << 20;

/// The addresses that the payload probes, in its order, as probe-payload's `probes` lists them:
/// every page of the first MiB of [`PROBES`], then the start of every MiB after it.
pub fn probes() -> impl Iterator<Item = u64> {
    let pages = (PROBES.start..PROBES.start + MIB).step_by(PAGE_SIZE as usize);
    let mibs = (PROBES.start + MIB..PROBES.end).step_by(MIB as usize);
    pages.chain(mibs)
}

impl TestVm {
    /// Runs probe-payload, with its console output to `console`, and returns its exit status,
    /// after which the console gets a summary line with the probes that exited. Fails on an exit
    /// for an unmapped page that isn't the payload's next probe, a read and then a write of each
    /// address of [`probes`] in turn, and if the payload exits with status 0 before all of them
    /// exited. The VM's memory must end at or below the probes' start.
    pub fn run_probes(&mut self, console: &mut impl Write) -> Result<u8> {
        let size = self.memory.layout.size() as u64;
        ensure!(
            size <= PROBES.start,
            "the probes, from {:#x}, need at most {} MiB of memory",
            PROBES.start,
            PROBES.start >> 20
        );
        let mut expected = probes().flat_map(|gpa| [(gpa, true), (gpa, false)]);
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
                    let Some((gpa, read)) = expected.next() else {
                        bail!(
                            "the payload accessed GPA {:#x} after its probes",
                            memory.gpa
                        );
                    };
                    answer(&mut self.vp, &mut self.memory, &memory, gpa, read)?;
                    if read {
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
                    if status == 0 && expected.next().is_some() {
                        let total = probes().count();
                        bail!(
                            "the payload exited with status 0 after {reads} reads and {writes} \
                             writes of its {total} probes"
                        );
                    }
                    return Ok(status);
                }
            }
        }
    }
}

/// Completes the payload's next probe, a read of `gpa` if `read`, else a write, which `intercept`
/// must report: a read gets [`ANSWER`] XOR the address in RAX, and the VP goes past the probe.
fn answer(
    vp: &mut Vp,
    memory: &mut Memory,
    intercept: &MemoryIntercept,
    gpa: u64,
    read: bool,
) -> Result<()> {
    let reported = intercept.gpa;
    ensure!(
        reported == gpa,
        "hv reported an access to GPA {reported:#x} where the payload's next probe is of {gpa:#x}"
    );
    ensure!(
        intercept.header.execution_state.0 & ExecutionState::INTERRUPTION_PENDING == 0,
        "the payload's access to GPA {gpa:#x} came during an event's delivery"
    );
    let (access, probe) = if read {
        (AccessType::READ, READ)
    } else {
        (AccessType::WRITE, WRITE)
    };
    let rip = intercept.header.rip;
    let mut instruction = [0; READ.len()];
    let at_rip = memory
        .read(rip, &mut instruction)
        .then_some(&instruction[..]);
    let count =
        usize::from(intercept.instruction_byte_count).min(intercept.instruction_bytes.len());
    let bytes = &intercept.instruction_bytes[..count];
    ensure!(
        intercept.header.access_type == access && is_probe(&probe, at_rip, bytes),
        "the payload's access {} to GPA {gpa:#x} isn't its probe: {at_rip:02x?} at RIP {rip:#x}, \
         with hv's bytes {bytes:02x?}",
        intercept.header.access_type.0
    );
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
    registers.rip = rip + probe.len() as u64;
    registers.dirty |= RegisterPage::DIRTY_INSTRUCTION_POINTER;
    Ok(())
}

/// Whether the instruction that exited is `probe`: the payload's memory holds it at RIP, `at_rip`,
/// which hv-testvmm reads itself, since the payload's page tables map its code one to one; and the
/// bytes that hv reported agree with it. hv may report fewer of an instruction's bytes than its
/// length (hv-abi's `MemoryIntercept`), none if it fetched none.
fn is_probe(probe: &[u8], at_rip: Option<&[u8]>, reported: &[u8]) -> bool {
    at_rip == Some(probe)
        && reported
            .iter()
            .zip(probe)
            .all(|(byte, probed)| byte == probed)
}

#[cfg(test)]
mod tests;
