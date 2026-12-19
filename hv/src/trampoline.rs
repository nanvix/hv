// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The AP startup trampoline (SDM Vol. 3A §11.4.4, §12.8.5). A start-up IPI starts an AP in real
//! mode at the start of a page below 1 MiB, and the bootstrap processor copies the code below and
//! its parameters there. The code loads a temporary GDT, enters protected mode, enables paging on
//! startup page tables, and so enters 64-bit mode. Their root is the next page, and they map the
//! code's page at its own address and share the upper half of hv's page tables: hv's image and
//! the direct map. The code then moves to the AP's stack and calls the AP's entry point in hv's
//! image, which moves the AP onto hv's page tables.
//!
//! The code is position-independent: it reaches its parameters through CS's base in real mode,
//! through the page's address in EBX in protected mode, and RIP-relative in 64-bit mode. Only the
//! parameters hold linear addresses, and the bootstrap processor writes them.

use core::arch::global_asm;
use core::fmt;
use core::mem::offset_of;
use core::ptr;

use hv_abi::boot::{PAGE_SIZE, PhysRange};
use hv_intrinsics::{cr, msr};

use crate::memory;
use crate::percpu::PerCpu;

/// IA32_EFER (SDM Vol. 4 Table 2-2), and the bits of it that an AP takes over: IA-32e mode enable
/// and no-execute enable, which hv's page tables need. The others wait for the AP's own setup,
/// since the trampoline runs without an IDT, where a fault is a triple fault: EFER.SVME, for one,
/// faults on a CPU with SVM disabled, so each CPU sets it itself, if it can (`svm::start`). And
/// CR4.PCIDE, which only IA-32e mode can set.
const EFER_MSR: u32 = 0xc000_0080;
const EFER_LME: u64 = 1 << 8;
const EFER_NXE: u64 = 1 << 11;
const CR4_PCIDE: u64 = 1 << 17;

/// The frames of the startup page tables below their root: a page-directory-pointer table, a page
/// directory, and a page table, which map the code's page.
pub const TABLE_FRAMES: u64 = 3;

/// The entries of a page-table page, and an entry's present and writable bits (SDM Vol. 3A
/// §5.5.4).
const ENTRIES: usize = 512;
const PRESENT: u64 = 1 << 0;
const WRITABLE: u64 = 1 << 1;

/// The first entry of a PML4 that maps the upper half of the address space.
const UPPER_HALF: usize = ENTRIES / 2;

/// The temporary GDT: a 32-bit code segment, a data segment, and a 64-bit code segment, all flat.
const CODE32_SELECTOR: u16 = 0x08;
const DATA_SELECTOR: u16 = 0x10;
const CODE64_SELECTOR: u16 = 0x18;
const GDT: [u64; 4] = [
    0,
    0x00cf_9b00_0000_ffff,
    0x00cf_9300_0000_ffff,
    0x00af_9b00_0000_ffff,
];

/// An operand of `lgdt` or `lidt`: a limit and a base. The trampoline loads them in real mode,
/// which takes 24 bits of the base: the page is below 1 MiB.
#[repr(C, packed)]
#[derive(Clone, Copy)]
struct Pseudo {
    limit: u16,
    base: u32,
}

/// An operand of an indirect far jump: an offset and a selector.
#[repr(C, packed)]
#[derive(Clone, Copy)]
struct Far {
    offset: u32,
    selector: u16,
}

/// What the code reads, at the end of its page.
#[repr(C)]
struct Parameters {
    gdt: [u64; 4],
    /// The bootstrap processor's CR0 and CR4, and the bits of its IA32_EFER, which the AP takes
    /// over, and the startup page tables' root.
    cr0: u64,
    cr3: u64,
    cr4: u64,
    efer: u64,
    /// The AP's stack, and its entry point and the arguments of the call.
    stack: u64,
    entry: u64,
    arg: u64,
    root: u64,
    gdtr: Pseudo,
    /// An empty IDT: an exception before hv's IDT is loaded shuts the processor down.
    idtr: Pseudo,
    /// The code's 32-bit and 64-bit parts.
    far32: Far,
    far64: Far,
}

/// The parameters' offset in the page.
const PARAMETERS: usize = PAGE_SIZE as usize - size_of::<Parameters>();

global_asm!(
    ".pushsection .rodata.hv_ap_trampoline, \"a\"",
    ".global hv_ap_trampoline",
    "hv_ap_trampoline:",
    ".code16",
    "cli",
    "cld",
    // In real mode, CS's base is the page's address, which EBX keeps for protected mode.
    "mov ax, cs",
    "mov ds, ax",
    "movzx ebx, ax",
    "shl ebx, 4",
    "lidt [{idtr}]",
    "lgdt [{gdtr}]",
    // Protected mode, with the bootstrap processor's CR0 apart from paging.
    "mov eax, [{cr0}]",
    "btr eax, 31",
    "mov cr0, eax",
    "jmp fword ptr [{far32}]",
    ".code32",
    ".global hv_ap_trampoline_32",
    "hv_ap_trampoline_32:",
    "mov ax, {data}",
    "mov ds, ax",
    "mov es, ax",
    "mov ss, ax",
    // PAE, the PML4, and IA32_EFER.LME, then paging: IA-32e mode, still in a 32-bit segment.
    "mov eax, [ebx + {cr4}]",
    "mov cr4, eax",
    "mov eax, [ebx + {cr3}]",
    "mov cr3, eax",
    "mov ecx, {efer_msr}",
    "mov eax, [ebx + {efer}]",
    "mov edx, [ebx + {efer} + 4]",
    "wrmsr",
    "mov eax, [ebx + {cr0}]",
    "mov cr0, eax",
    "jmp fword ptr [ebx + {far64}]",
    ".code64",
    ".global hv_ap_trampoline_64",
    "hv_ap_trampoline_64:",
    "lea rbx, [rip + hv_ap_trampoline]",
    "mov rsp, [rbx + {stack}]",
    "mov rdi, [rbx + {arg}]",
    "mov rsi, [rbx + {root}]",
    "xor ebp, ebp",
    "call qword ptr [rbx + {entry}]",
    "ud2",
    ".global hv_ap_trampoline_end",
    "hv_ap_trampoline_end:",
    ".popsection",
    idtr = const PARAMETERS + offset_of!(Parameters, idtr),
    gdtr = const PARAMETERS + offset_of!(Parameters, gdtr),
    cr0 = const PARAMETERS + offset_of!(Parameters, cr0),
    cr3 = const PARAMETERS + offset_of!(Parameters, cr3),
    cr4 = const PARAMETERS + offset_of!(Parameters, cr4),
    efer = const PARAMETERS + offset_of!(Parameters, efer),
    stack = const PARAMETERS + offset_of!(Parameters, stack),
    entry = const PARAMETERS + offset_of!(Parameters, entry),
    arg = const PARAMETERS + offset_of!(Parameters, arg),
    root = const PARAMETERS + offset_of!(Parameters, root),
    far32 = const PARAMETERS + offset_of!(Parameters, far32),
    far64 = const PARAMETERS + offset_of!(Parameters, far64),
    data = const DATA_SELECTOR,
    efer_msr = const EFER_MSR,
);

unsafe extern "C" {
    static hv_ap_trampoline: u8;
    static hv_ap_trampoline_32: u8;
    static hv_ap_trampoline_64: u8;
    static hv_ap_trampoline_end: u8;
}

/// The function that an AP calls with its data and the root of hv's page tables once it runs in
/// 64-bit mode.
pub type Entry = extern "C" fn(cpu: &'static PerCpu, root: u64) -> !;

/// The trampoline, installed in its pages.
pub struct Trampoline {
    page: u64,
}

/// Why the trampoline can't be installed.
pub enum Error {
    /// The pages aren't two page-aligned pages below 1 MiB.
    Pages(u64),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pages(base) => write!(f, "{base:#x} doesn't start two pages below 1 MiB"),
        }
    }
}

impl Trampoline {
    /// Copies the trampoline into the first page of `pages` (BootInfo's `ap_trampoline`), with
    /// the processor's current CR0 and CR4 as the APs' own, apart from CR4.PCIDE, which hv doesn't
    /// use, and its IA32_EFER's LME and NXE. The startup page tables go in the second page, their
    /// root, and in the `TABLE_FRAMES` frames from `tables`; they share the upper half of the page
    /// tables at `root`, which the APs move to.
    ///
    /// # Safety
    ///
    /// Nothing else uses the pages or the frames, which `memory::virt` reaches, and they stay in
    /// place, mapping what they map now, until every AP has moved onto hv's page tables or got
    /// INIT. The page tables at `root` are hv's, which map hv's image in their upper half, and
    /// stay in place for good: the APs keep them.
    pub unsafe fn install(pages: PhysRange, tables: u64, root: u64) -> Result<Self, Error> {
        let base = pages.base;
        let end = base.checked_add(2 * PAGE_SIZE);
        if !base.is_multiple_of(PAGE_SIZE)
            || pages.size < 2 * PAGE_SIZE
            || end.is_none_or(|end| end > 1 << 20)
        {
            return Err(Error::Pages(base));
        }
        let pml4 = base + PAGE_SIZE;
        // SAFETY: the caller hands over the pages and the frames, and `root` is hv's PML4.
        unsafe { map_code(pml4, tables, base, root) };
        let start = &raw const hv_ap_trampoline as u64;
        let offset = |label: *const u8| (label as u64 - start) as u32;
        let size = offset(&raw const hv_ap_trampoline_end) as usize;
        assert!(
            size <= PARAMETERS,
            "the AP trampoline overlaps its parameters"
        );
        let parameters = Parameters {
            gdt: GDT,
            cr0: cr::read_cr0(),
            cr3: pml4,
            cr4: cr::read_cr4() & !CR4_PCIDE,
            // SAFETY: IA32_EFER exists on every x86-64 processor, and reading it has no side effect.
            efer: unsafe { msr::read(EFER_MSR) } & (EFER_LME | EFER_NXE),
            stack: 0,
            entry: 0,
            arg: 0,
            root,
            gdtr: Pseudo {
                limit: (size_of::<[u64; 4]>() - 1) as u16,
                base: (base as usize + PARAMETERS + offset_of!(Parameters, gdt)) as u32,
            },
            idtr: Pseudo { limit: 0, base: 0 },
            far32: Far {
                offset: base as u32 + offset(&raw const hv_ap_trampoline_32),
                selector: CODE32_SELECTOR,
            },
            far64: Far {
                offset: base as u32 + offset(&raw const hv_ap_trampoline_64),
                selector: CODE64_SELECTOR,
            },
        };
        let page = memory::virt(base);
        // SAFETY: `virt` reaches the page, which is writable there and only this code uses; the
        // code is `size` bytes of hv's read-only data, and the parameters come after it.
        unsafe {
            ptr::copy_nonoverlapping(start as *const u8, page, size);
            ptr::write(page.add(PARAMETERS).cast::<Parameters>(), parameters);
        }
        Ok(Self { page: base })
    }

    /// The start-up IPI's vector: the page's number.
    pub fn vector(&self) -> u8 {
        (self.page >> 12) as u8
    }

    /// Makes the next AP that starts call `entry(cpu, root)` on the stack that ends at `stack`,
    /// with the `root` that `install` got.
    ///
    /// # Safety
    ///
    /// No AP runs the trampoline, and `stack` is the top of a stack that only that AP uses,
    /// aligned to 16 bytes, in the upper half of hv's page tables, which the startup tables share:
    /// hv's stack region (`stacks`), below its image.
    pub unsafe fn prepare(&self, entry: Entry, cpu: &'static PerCpu, stack: u64) {
        let parameters = memory::virt(self.page)
            .wrapping_add(PARAMETERS)
            .cast::<Parameters>();
        // SAFETY: `install` wrote the parameters, which `virt` reaches, and no AP reads them now.
        unsafe {
            (*parameters).stack = stack;
            (*parameters).entry = entry as usize as u64;
            (*parameters).arg = cpu as *const PerCpu as u64;
        }
    }
}

/// Builds the startup page tables: the PML4 at `pml4` maps the page at `code` at its own address,
/// present and executable but read-only, through the three tables at `tables`, and shares the
/// upper half of the PML4 at `root`.
///
/// # Safety
///
/// `virt` reaches the four pages, which only this code uses, and `root` is a PML4.
unsafe fn map_code(pml4: u64, tables: u64, code: u64, root: u64) {
    let index = |level: u32| (code >> (12 + 9 * level)) as usize % ENTRIES;
    let [pdpt, pd, pt] = [0, 1, 2].map(|frame| tables + frame * PAGE_SIZE);
    // SAFETY: the caller hands over the four pages, which `virt` reaches, and `root` is a PML4
    // apart from them.
    let ([pml4_table, pdpt_table, pd_table, pt_table], root) = unsafe {
        (
            [pml4, pdpt, pd, pt].map(|frame| &mut *memory::virt(frame).cast::<[u64; ENTRIES]>()),
            &*memory::virt(root).cast::<[u64; ENTRIES]>(),
        )
    };
    *pml4_table = [0; ENTRIES];
    pml4_table[UPPER_HALF..].copy_from_slice(&root[UPPER_HALF..]);
    pml4_table[index(3)] = pdpt | PRESENT | WRITABLE;
    *pdpt_table = [0; ENTRIES];
    pdpt_table[index(2)] = pd | PRESENT | WRITABLE;
    *pd_table = [0; ENTRIES];
    pd_table[index(1)] = pt | PRESENT | WRITABLE;
    *pt_table = [0; ENTRIES];
    pt_table[index(0)] = code | PRESENT;
}
