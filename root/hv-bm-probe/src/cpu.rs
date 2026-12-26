// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Each logical CPU's CPUID: its leaves whole, in `cpuid/cpu<N>.txt`, and in cpu.json what hv reads
//! of them: the CPU's identity, and the inputs of hv's choice of speculation mitigations (hv-vp's
//! `mitigation::Enumerated`), IA32_ARCH_CAPABILITIES included. Hybrid parts enumerate those by
//! core type, and only the CPUs that enumerate the boot CPU's controls of IA32_SPEC_CTRL run
//! children, so they're recorded per CPU.

#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::io;

use anyhow::Result;
use serde::Serialize;

use crate::Ctx;
use crate::out::hex;
use crate::sys::{self, Cpu, Failures};

/// CPUID's records, by leaf and subleaf: EAX, EBX, ECX, and EDX.
pub(crate) type Leaves = BTreeMap<(u32, u32), [u32; 4]>;

pub(crate) const EAX: usize = 0;
pub(crate) const EBX: usize = 1;
pub(crate) const ECX: usize = 2;
pub(crate) const EDX: usize = 3;

/// The first leaves of CPUID's ranges, the basic, the hypervisor's, and the extended leaves, whose
/// EAX gives their range's last leaf.
const BASIC: u32 = 0;
const HYPERVISOR: u32 = 0x4000_0000;
const EXTENDED: u32 = 0x8000_0000;

/// The most leaves that the probe reads of a range.
const RANGE: u32 = 0x100;

/// CPUID.1:ECX[31]: a hypervisor runs the CPU, and has leaves of its own.
const HYPERVISOR_PRESENT: u32 = 1 << 31;

/// CPUID.(EAX=7,ECX=0):EDX[15]: the part is hybrid, and CPUID.1AH gives each CPU's core type.
const HYBRID: u32 = 1 << 15;

/// CPUID.(EAX=7,ECX=0):EDX[29]: the CPU has IA32_ARCH_CAPABILITIES.
pub(crate) const ARCH_CAPABILITIES: u32 = 1 << 29;

pub(crate) const IA32_ARCH_CAPABILITIES: u32 = 0x10a;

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

/// What cpu.json says of a CPU, with its registers in hexadecimal.
#[derive(Serialize)]
struct Record {
    cpu: u32,
    /// CPUID.0's vendor, such as "GenuineIntel".
    vendor: String,
    /// CPUID.1:EAX, the processor's signature, and its family, model, and stepping.
    signature: String,
    family: u32,
    model: u32,
    stepping: u32,
    /// The microcode's revision, as Linux reports it, if it does: it may not in a VM.
    microcode: Option<String>,
    /// The CPU's x2APIC ID, from CPUID.1FH, or else 0BH, if the CPU has either.
    x2apic_id: Option<u32>,
    /// On a hybrid part, the core type, CPUID.1AH:EAX[31:24]: 0x20 for an E-core (Intel Atom),
    /// 0x40 for a P-core (Intel Core).
    core_type: Option<String>,
    /// CPUID.1:ECX, CPUID.(EAX=7,ECX=0):EDX, CPUID.(EAX=7,ECX=2):EDX, CPUID.80000008H:EBX, and
    /// CPUID.80000021H's EAX and ECX, which hv's choice of mitigations reads, and its check that the
    /// CPU lacks no fix that it needs. A leaf or subleaf that the CPU doesn't have reads as 0.
    leaf1_ecx: String,
    leaf7_edx: String,
    leaf7_2_edx: String,
    leaf8000_0008_ebx: String,
    leaf8000_0021_eax: String,
    leaf8000_0021_ecx: String,
    /// IA32_ARCH_CAPABILITIES, if CPUID enumerates it and RDMSR reads it.
    arch_capabilities: Option<String>,
}

#[derive(Serialize)]
struct Cpus {
    cpus: Vec<Record>,
}

/// Writes each online CPU's leaves to `cpuid/cpu<N>.txt`, in a directory that holds only this run's
/// dumps, and cpu.json. A CPU whose CPUID fails is left out, and an MSR or a microcode version that
/// can't be read is null; either fails the collector once the records are written.
pub fn collect(ctx: &Ctx) -> Result<()> {
    let cpus = sys::cpus(&ctx.root)?;
    ctx.out.clear("cpuid")?;
    let mut records = Vec::new();
    let mut failures = Failures::default();
    for n in cpus {
        let leaves = match read(ctx.cpu.as_ref(), n) {
            Ok(leaves) => leaves,
            Err(error) => {
                failures.add(n, "CPUID", error);
                continue;
            }
        };
        ctx.out.text(&format!("cpuid/cpu{n}.txt"), &dump(&leaves))?;
        let version = format!("/sys/devices/system/cpu/cpu{n}/microcode/version");
        let microcode = sys::text(&ctx.root, &version).unwrap_or_else(|error| {
            failures.add(n, "the microcode's version", error.root_cause());
            None
        });
        let mut record = record(n, &leaves, microcode);
        if register(&leaves, 7, 0, EDX) & ARCH_CAPABILITIES != 0 {
            match ctx.cpu.rdmsr(n, IA32_ARCH_CAPABILITIES) {
                Ok(value) => record.arch_capabilities = value.map(hex),
                Err(error) => failures.add(n, "IA32_ARCH_CAPABILITIES", error),
            }
        }
        records.push(record);
    }
    ctx.out.json("cpu.json", &Cpus { cpus: records })?;
    failures.check()
}

/// What vmx.json and locks.json say of each CPU: each MSR's value by its index, or null where
/// RDMSR faults.
#[derive(Serialize)]
pub struct Msrs {
    cpus: Vec<CpuMsrs>,
}

#[derive(Serialize)]
struct CpuMsrs {
    cpu: u32,
    msrs: BTreeMap<String, Option<String>>,
}

/// Reads MSRs `indices` on every online CPU. A CPU whose MSRs can't be read keeps those read before;
/// `failures` says which, for the collector to report once it has written its records.
pub fn msrs(ctx: &Ctx, indices: &[u32], failures: &mut Failures) -> Result<Msrs> {
    let mut cpus = Vec::new();
    for n in sys::cpus(&ctx.root)? {
        let mut msrs = BTreeMap::new();
        for &index in indices {
            match ctx.cpu.rdmsr(n, index) {
                Ok(value) => {
                    msrs.insert(hex(index), value.map(hex));
                }
                Err(error) => {
                    failures.add(n, &format!("MSR {index:#x}"), error);
                    break;
                }
            }
        }
        cpus.push(CpuMsrs { cpu: n, msrs });
    }
    Ok(Msrs { cpus })
}

/// CPU `n`'s leaves: each range's up to its last leaf, and at most its first `RANGE` leaves, and the
/// hypervisor's only if CPUID.1 says that one runs the CPU. A range whose last leaf comes before its
/// first has only that first leaf.
pub(crate) fn read(cpu: &dyn Cpu, n: u32) -> io::Result<Leaves> {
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
pub(crate) fn register(leaves: &Leaves, leaf: u32, subleaf: u32, index: usize) -> u32 {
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

/// CPU `n`'s record, from its leaves and its microcode's revision.
fn record(n: u32, leaves: &Leaves, microcode: Option<String>) -> Record {
    let vendor: Vec<u8> = [EBX, EDX, ECX]
        .into_iter()
        .flat_map(|index| register(leaves, 0, 0, index).to_le_bytes())
        .collect();
    let signature = register(leaves, 1, 0, EAX);
    let (family, model) = family_model(signature);
    let x2apic_id = [0x1f, 0xb]
        .into_iter()
        .find(|&leaf| register(leaves, leaf, 0, EBX) != 0)
        .map(|leaf| register(leaves, leaf, 0, EDX));
    let hybrid = register(leaves, 7, 0, EDX) & HYBRID != 0;
    Record {
        cpu: n,
        vendor: String::from_utf8_lossy(&vendor).into_owned(),
        signature: hex(signature),
        family,
        model,
        stepping: signature & 0xf,
        microcode,
        x2apic_id,
        core_type: hybrid.then(|| hex(register(leaves, 0x1a, 0, EAX) >> 24)),
        leaf1_ecx: hex(register(leaves, 1, 0, ECX)),
        leaf7_edx: hex(register(leaves, 7, 0, EDX)),
        leaf7_2_edx: hex(register(leaves, 7, 2, EDX)),
        leaf8000_0008_ebx: hex(register(leaves, EXTENDED + 8, 0, EBX)),
        leaf8000_0021_eax: hex(register(leaves, EXTENDED + 0x21, 0, EAX)),
        leaf8000_0021_ecx: hex(register(leaves, EXTENDED + 0x21, 0, ECX)),
        arch_capabilities: None,
    }
}

/// The family and model of the processor signature `signature`, as the SDM combines its fields:
/// the extended family counts only with family 0xF, and the extended model only with family 6 or
/// 0xF.
fn family_model(signature: u32) -> (u32, u32) {
    let family = (signature >> 8) & 0xf;
    let model = (signature >> 4) & 0xf;
    let extended_model = (signature >> 16) & 0xf;
    let extended_family = (signature >> 20) & 0xff;
    (
        if family == 0xf {
            family + extended_family
        } else {
            family
        },
        if family == 6 || family == 0xf {
            (extended_model << 4) | model
        } else {
            model
        },
    )
}
