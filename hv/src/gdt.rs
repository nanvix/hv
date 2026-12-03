// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The GDT and the TSS (SDM Vol. 3A §3.4.5, §10.7): hv's flat code and data segments, and the
//! stacks that the interrupt stack table (IST) switches to for exceptions that may arrive on a
//! broken stack.

use core::mem;

use hv_intrinsics::segment;

/// The selector of hv's 64-bit code segment.
pub const CODE_SELECTOR: u16 = 0x08;
/// The selector of hv's data segment.
pub const DATA_SELECTOR: u16 = 0x10;
/// The selector of the CPU's TSS.
pub const TSS_SELECTOR: u16 = 0x18;

/// A 64-bit code segment: present, DPL 0, execute/read, accessed.
const CODE_DESCRIPTOR: u64 = 0x00af_9b00_0000_ffff;
/// A flat data segment: present, DPL 0, read/write, accessed.
const DATA_DESCRIPTOR: u64 = 0x00cf_9300_0000_ffff;
/// The type and flags of a TSS descriptor: present, DPL 0, available 64-bit TSS.
const TSS_ACCESS: u64 = 0x89;

/// The IST slots of the exceptions that may arrive on a broken stack, each with a stack of its
/// own.
pub const IST_DOUBLE_FAULT: u8 = 1;
pub const IST_NMI: u8 = 2;
pub const IST_MACHINE_CHECK: u8 = 3;

const IST_STACKS: usize = 3;
const IST_STACK_SIZE: usize = 16 << 10;

/// The 64-bit TSS. hv runs only at CPL 0, so the processor uses it only for the IST.
#[repr(C, packed(4))]
struct Tss {
    reserved0: u32,
    rsp: [u64; 3],
    reserved1: u64,
    ist: [u64; 7],
    reserved2: u64,
    reserved3: u16,
    io_map_base: u16,
}

/// One CPU's descriptor tables and IST stacks.
#[repr(C, align(4096))]
pub struct CpuTables {
    /// The stacks of IST1 to IST3.
    ist: [[u8; IST_STACK_SIZE]; IST_STACKS],
    gdt: [u64; 5],
    tss: Tss,
}

impl CpuTables {
    /// Tables that [`load`] fills in. They're all zeros, so a static of them lives in `.bss`.
    pub const fn new() -> Self {
        Self {
            ist: [[0; IST_STACK_SIZE]; IST_STACKS],
            gdt: [0; 5],
            tss: Tss {
                reserved0: 0,
                rsp: [0; 3],
                reserved1: 0,
                ist: [0; 7],
                reserved2: 0,
                reserved3: 0,
                io_map_base: 0,
            },
        }
    }

    /// The linear address of the GDT in the tables at `tables`. It's address arithmetic, with no
    /// reference to the tables, so it can't conflict with [`load`]'s, even on another CPU.
    pub fn gdt_base(tables: *const Self) -> u64 {
        tables as u64 + mem::offset_of!(Self, gdt) as u64
    }

    /// The linear address of the TSS in the tables at `tables`, computed as [`Self::gdt_base`].
    pub fn tss_base(tables: *const Self) -> u64 {
        tables as u64 + mem::offset_of!(Self, tss) as u64
    }
}

/// Fills in `tables` and loads them: the GDT, the segment registers, and the task register.
///
/// # Safety
///
/// `tables` points to tables that stay in place for good, and that nothing else references or
/// uses.
pub unsafe fn load(tables: *mut CpuTables) {
    // SAFETY: the caller guarantees that this is the only reference.
    let tables = unsafe { &mut *tables };
    let mut ist = [0; 7];
    for (slot, stack) in ist.iter_mut().zip(&tables.ist) {
        *slot = stack.as_ptr_range().end as u64;
    }
    tables.tss.ist = ist;
    // An I/O map base beyond the TSS's limit means that there's no I/O permission bitmap.
    tables.tss.io_map_base = size_of::<Tss>() as u16;
    let [tss_low, tss_high] = tss_descriptor(&raw const tables.tss as u64);
    tables.gdt = [0, CODE_DESCRIPTOR, DATA_DESCRIPTOR, tss_low, tss_high];
    let gdt = &raw const tables.gdt;
    // SAFETY: the GDT holds the descriptors that the selectors name, and it lives as long as the
    // TSS, for good.
    unsafe {
        segment::load_gdt(gdt as u64, (size_of::<[u64; 5]>() - 1) as u16);
        segment::load_segments(CODE_SELECTOR, DATA_SELECTOR);
        segment::load_tr(TSS_SELECTOR);
    }
}

/// The 16-byte system-segment descriptor of the TSS at `base` (SDM Vol. 3A §10.2.3).
fn tss_descriptor(base: u64) -> [u64; 2] {
    let limit = size_of::<Tss>() as u64 - 1;
    let low = (limit & 0xffff)
        | (base & 0xff_ffff) << 16
        | TSS_ACCESS << 40
        | (limit & 0xf_0000) << 32
        | (base & 0xff00_0000) << 32;
    [low, base >> 32]
}
