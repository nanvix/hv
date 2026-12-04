// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Each logical CPU's CPUID, its leaves whole, in `cpuid/cpu<N>.txt`. Hybrid parts enumerate by
//! core type, and what hv decides from CPUID, such as which CPUs run children, can then differ
//! between CPUs, so every CPU's leaves are recorded.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::io;

use anyhow::{Result, bail};

use crate::Ctx;
use crate::sys::{self, Cpu};

/// CPUID's records, by leaf and subleaf: EAX, EBX, ECX, and EDX.
type Leaves = BTreeMap<(u32, u32), [u32; 4]>;

const EAX: usize = 0;
const ECX: usize = 2;

/// The first leaves of CPUID's ranges, the basic, the hypervisor's, and the extended leaves, whose
/// EAX gives their range's last leaf.
const BASIC: u32 = 0;
const HYPERVISOR: u32 = 0x4000_0000;
const EXTENDED: u32 = 0x8000_0000;

/// The most leaves that the probe reads of a range.
const RANGE: u32 = 0x100;

/// CPUID.1:ECX[31]: a hypervisor runs the CPU, and has leaves of its own.
const HYPERVISOR_PRESENT: u32 = 1 << 31;

/// Which of a leaf's subleaves past 0 the probe reads. It always reads subleaf 0.
#[derive(Clone, Copy)]
enum Subleaves {
    None,
    /// Up to the last one, which subleaf 0's EAX gives, and at most 32 in all, as for leaf 7.
    Counted,
    /// Up to one whose level type, ECX[15:8], is 0, which ends them: the topology leaves'.
    Levels,
    /// Up to one whose cache type, EAX[4:0], is 0, which ends them: the cache leaves'.
    Caches,
    /// Those of the first 64 that aren't all zeros, such as the XSAVE components'.
    Sparse,
}

impl Subleaves {
    fn of(leaf: u32) -> Subleaves {
        match leaf {
            0x4 | 0x8000_001d => Subleaves::Caches,
            0x7 | 0x14 | 0x17 | 0x18 | 0x1d | 0x20 => Subleaves::Counted,
            0xb | 0x1f | 0x8000_0026 => Subleaves::Levels,
            0xd | 0xf | 0x10 | 0x12 | 0x1b | 0x1e | 0x23 | 0x24 | 0x8000_0020 => Subleaves::Sparse,
            _ => Subleaves::None,
        }
    }

    /// How many subleaves to read at most, subleaf 0 included, given subleaf 0's EAX.
    fn count(self, eax: u32) -> u32 {
        match self {
            Subleaves::None => 1,
            Subleaves::Counted => eax.min(31) + 1,
            Subleaves::Levels | Subleaves::Caches => 16,
            Subleaves::Sparse => 64,
        }
    }

    /// Whether `registers`, a subleaf's, end the leaf's subleaves.
    fn ends(self, registers: [u32; 4]) -> bool {
        match self {
            Subleaves::Levels => registers[ECX] & 0xff00 == 0,
            Subleaves::Caches => registers[EAX] & 0x1f == 0,
            _ => false,
        }
    }
}

/// Writes each online CPU's leaves to `cpuid/cpu<N>.txt`, in a directory that holds only this run's
/// dumps. A CPU whose CPUID fails is left out, and fails the collector once the others are written.
pub fn collect(ctx: &Ctx) -> Result<()> {
    let cpus = sys::cpus(&ctx.root)?;
    ctx.out.clear("cpuid")?;
    let mut failed = Vec::new();
    for n in cpus {
        match read(ctx.cpu.as_ref(), n) {
            Ok(leaves) => ctx.out.text(&format!("cpuid/cpu{n}.txt"), &dump(&leaves))?,
            Err(error) => failed.push(format!("CPU {n} ({error})")),
        }
    }
    if !failed.is_empty() {
        bail!("CPUID failed on {}", failed.join(", "));
    }
    Ok(())
}

/// CPU `n`'s leaves: each range's up to its last leaf, and at most its first `RANGE` leaves, and the
/// hypervisor's only if CPUID.1 says that one runs the CPU. A range whose last leaf comes before its
/// first has only that first leaf.
fn read(cpu: &dyn Cpu, n: u32) -> io::Result<Leaves> {
    let mut leaves = Leaves::new();
    for first in [BASIC, HYPERVISOR, EXTENDED] {
        if first == HYPERVISOR && register(&leaves, 1, 0, ECX) & HYPERVISOR_PRESENT == 0 {
            continue;
        }
        let last = cpu.cpuid(n, first, 0)?[EAX];
        let count = last
            .checked_sub(first)
            .map_or(1, |past| past.min(RANGE - 1) + 1);
        for leaf in first..first + count {
            read_leaf(cpu, n, leaf, &mut leaves)?;
        }
    }
    Ok(leaves)
}

/// Reads the subleaves of CPU `n`'s leaf `leaf` into `leaves`.
fn read_leaf(cpu: &dyn Cpu, n: u32, leaf: u32, leaves: &mut Leaves) -> io::Result<()> {
    let subleaves = Subleaves::of(leaf);
    let first = cpu.cpuid(n, leaf, 0)?;
    leaves.insert((leaf, 0), first);
    if subleaves.ends(first) {
        return Ok(());
    }
    for subleaf in 1..subleaves.count(first[EAX]) {
        let registers = cpu.cpuid(n, leaf, subleaf)?;
        if subleaves.ends(registers) {
            break;
        }
        if !matches!(subleaves, Subleaves::Sparse) || registers != [0; 4] {
            leaves.insert((leaf, subleaf), registers);
        }
    }
    Ok(())
}

/// Register `index` of leaf `leaf`'s subleaf `subleaf`, or 0 if the CPU doesn't have it: CPUID
/// reads as 0 for a subleaf past a leaf's last.
fn register(leaves: &Leaves, leaf: u32, subleaf: u32, index: usize) -> u32 {
    leaves
        .get(&(leaf, subleaf))
        .map_or(0, |registers| registers[index])
}

/// `leaves` as text, one per line, as `cpuid -r` prints them:
/// `   0x00000007 0x00: eax=0x00000002 ebx=0xf2bf27ef ecx=0x1b405f6e edx=0xbc18c410`.
fn dump(leaves: &Leaves) -> String {
    let line = |(leaf, subleaf): &(u32, u32), [eax, ebx, ecx, edx]: &[u32; 4]| {
        format!(
            "   {leaf:#010x} {subleaf:#04x}: eax={eax:#010x} ebx={ebx:#010x} ecx={ecx:#010x} \
             edx={edx:#010x}\n"
        )
    };
    leaves
        .iter()
        .map(|(key, registers)| line(key, registers))
        .collect()
}
