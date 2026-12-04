// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The payload's machine: its memory, from GPA 0, with identity page tables and a GDT, and its
//! VP, in 64-bit mode at the payload's first byte, with interrupts off and the stack at the top
//! of memory. The VP's CPUID holds what hv supports at the leaves that 64-bit mode needs, and the
//! highest basic and extended leaves, which hv leaves to the VMM.

use anyhow::{Result, ensure};
use libhv::Hv;
use libhv::hv_abi::policy::{CpuidEntry, CpuidQuery};
use libhv::hv_abi::register::{RegisterName, SegmentRegister, TableRegister};

/// Where the payload is, and where it starts.
pub const PAYLOAD: u64 = 0x10_0000;
/// The most memory that the page tables map.
pub const MAX_MEMORY: u64 = 4 << 30;

/// The GDT: a null descriptor, a 64-bit code segment, and a data segment.
const GDT: u64 = 0x500;
const GDT_ENTRIES: [u64; 3] = [0, 0x00af_9b00_0000_ffff, 0x00cf_9300_0000_ffff];
const CODE: u16 = 0x08;
const DATA: u16 = 0x10;
/// The page tables: the PML4, the PDPT, and then a page directory of 2 MiB pages per GiB.
const PML4: u64 = 0x1000;
const PDPT: u64 = 0x2000;
const PD: u64 = 0x3000;
const PRESENT: u64 = 1 << 0;
const WRITABLE: u64 = 1 << 1;
const LARGE: u64 = 1 << 7;
/// The CPUID leaves of the VP's table: the basic and extended maximums, and the features.
const CPUID_LEAVES: [u32; 4] = [0, 1, 0x8000_0000, 0x8000_0001];
/// CPUID.01H:EDX.PAE and CPUID.80000001H:EDX.LM, which CR4.PAE and EFER.LME need.
const PAE: u32 = 1 << 6;
const LONG_MODE: u32 = 1 << 29;

/// The VP's CPUID table: what hv supports at [`CPUID_LEAVES`], which must include PAE and long
/// mode, with the highest basic and extended leaves that hv reports as zero.
pub fn cpuid(hv: &Hv) -> Result<Vec<CpuidEntry>> {
    let queries = CPUID_LEAVES.map(|leaf| CpuidQuery { leaf, subleaf: 0 });
    let mut results = hv.supported_cpuid(&queries)?;
    ensure!(
        results[1].edx & PAE != 0 && results[3].edx & LONG_MODE != 0,
        "hv doesn't support PAE and long mode for children"
    );
    // The highest basic and extended leaves are the VMM's to set: leaves 1 and 8000_0001h.
    results[0].eax = CPUID_LEAVES[1];
    results[2].eax = CPUID_LEAVES[3];
    let entry = |(leaf, result)| CpuidEntry {
        leaf,
        subleaf: 0,
        flags: 0,
        result,
        reserved: 0,
    };
    Ok(CPUID_LEAVES.into_iter().zip(results).map(entry).collect())
}

/// Writes the page tables and the GDT to `memory`.
pub fn write_tables(memory: &mut [u8]) {
    let gigabytes = (memory.len() as u64).div_ceil(1 << 30);
    write(memory, PML4, PDPT | PRESENT | WRITABLE);
    for gigabyte in 0..gigabytes {
        let pd = PD + gigabyte * 0x1000;
        write(memory, PDPT + gigabyte * 8, pd | PRESENT | WRITABLE);
        for entry in 0..512 {
            let page = gigabyte << 30 | entry << 21;
            write(memory, pd + entry * 8, page | PRESENT | WRITABLE | LARGE);
        }
    }
    for (index, &descriptor) in (0..).zip(&GDT_ENTRIES) {
        write(memory, GDT + index * 8, descriptor);
    }
}

fn write(memory: &mut [u8], gpa: u64, value: u64) {
    memory[gpa as usize..][..8].copy_from_slice(&value.to_le_bytes());
}

/// The VP's registers at the payload's entry, for `memory_size` bytes of memory.
pub fn registers(memory_size: u64) -> Vec<(RegisterName, u128)> {
    let flat = |selector, attributes| {
        segment(SegmentRegister {
            base: 0,
            limit: u32::MAX,
            selector,
            attributes,
        })
    };
    // Present, accessed, 4 KiB granular: 64-bit code, and read-write data.
    let (code, data) = (flat(CODE, 0xa09b), flat(DATA, 0xc093));
    // VM entry in 64-bit mode needs a busy 64-bit TSS, which the payload never uses.
    let tss = SegmentRegister {
        base: 0,
        limit: 0x67,
        selector: 0x18,
        attributes: 0x8b,
    };
    let gdt = TableRegister {
        reserved: [0; 3],
        limit: (size_of_val(&GDT_ENTRIES) - 1) as u16,
        base: GDT,
    };
    vec![
        // PG, NE, ET, and PE; PAE; LMA and LME.
        (RegisterName::CR0, 0x8000_0031),
        (RegisterName::CR3, PML4.into()),
        (RegisterName::CR4, 0x20),
        (RegisterName::EFER, 0x500),
        (RegisterName::CS, code),
        (RegisterName::DS, data),
        (RegisterName::ES, data),
        (RegisterName::FS, data),
        (RegisterName::GS, data),
        (RegisterName::SS, data),
        (RegisterName::TR, segment(tss)),
        (RegisterName::GDTR, table(gdt)),
        (RegisterName::RIP, PAYLOAD.into()),
        (RegisterName::RSP, memory_size.into()),
        (RegisterName::RFLAGS, 0x2),
    ]
}

/// A segment register's value, in the TLFS format.
fn segment(segment: SegmentRegister) -> u128 {
    u128::from(segment.base)
        | u128::from(segment.limit) << 64
        | u128::from(segment.selector) << 96
        | u128::from(segment.attributes) << 112
}

/// A table register's value, in the TLFS format.
fn table(table: TableRegister) -> u128 {
    u128::from(table.limit) << 48 | u128::from(table.base) << 64
}
