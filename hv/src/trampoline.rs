// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The AP startup trampoline (SDM Vol. 3A §11.4.4, §12.8.5). A start-up IPI starts an AP in real
//! mode at the start of a page below 1 MiB, and the bootstrap processor copies the code below and
//! its parameters there. The code loads a temporary GDT, enters protected mode, enables paging on
//! the bootstrap processor's page tables, which identity-map the page, and so enters 64-bit mode.
//! It then moves to the AP's stack and calls the AP's entry point in hv's image.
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

use crate::percpu::PerCpu;

/// IA32_EFER (SDM Vol. 4 Table 2-2), its IA-32e mode active flag, which the processor sets, and
/// CR4.PCIDE, which only IA-32e mode can set.
const EFER_MSR: u32 = 0xc000_0080;
const EFER_LMA: u64 = 1 << 10;
const CR4_PCIDE: u64 = 1 << 17;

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
    /// The bootstrap processor's control registers and IA32_EFER, which the AP takes over.
    cr0: u64,
    cr3: u64,
    cr4: u64,
    efer: u64,
    /// The AP's stack, and its entry point and the argument of the call.
    stack: u64,
    entry: u64,
    arg: u64,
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

/// The function that an AP calls with its data once it runs in 64-bit mode.
pub type Entry = extern "C" fn(cpu: &'static PerCpu) -> !;

/// The trampoline, installed in its page.
pub struct Trampoline {
    page: u64,
}

/// Why the trampoline can't be installed.
pub enum Error {
    /// The page isn't a page-aligned page below 1 MiB, in the identity map.
    Page(u64),
    /// The page tables lie above 4 GiB, where 32-bit code can't load them.
    PageTables(u64),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Page(base) => write!(f, "{base:#x} isn't a page below 1 MiB in the identity map"),
            Self::PageTables(cr3) => write!(f, "the page tables at {cr3:#x} are above 4 GiB"),
        }
    }
}

impl Trampoline {
    /// Copies the trampoline into `page` (BootInfo's `ap_trampoline`), with the processor's
    /// current control registers and IA32_EFER as the APs' own, apart from CR4.PCIDE, which hv
    /// doesn't use. The identity map, which must cover the page, ends at `identity_end`.
    ///
    /// # Safety
    ///
    /// Nothing else uses the page, and the page tables that CR3 points to stay in place, mapping
    /// what they map now, for as long as any AP runs on them: the APs keep this CR3 for good.
    pub unsafe fn install(page: PhysRange, identity_end: u64) -> Result<Self, Error> {
        let base = page.base;
        let end = base.checked_add(PAGE_SIZE);
        if !base.is_multiple_of(PAGE_SIZE)
            || page.size < PAGE_SIZE
            || end.is_none_or(|end| end > (1 << 20).min(identity_end))
        {
            return Err(Error::Page(base));
        }
        let cr3 = cr::read_cr3();
        if cr3 >> 32 != 0 {
            return Err(Error::PageTables(cr3));
        }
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
            cr3,
            cr4: cr::read_cr4() & !CR4_PCIDE,
            // SAFETY: IA32_EFER exists on every x86-64 processor, and reading it has no side effect.
            efer: unsafe { msr::read(EFER_MSR) } & !EFER_LMA,
            stack: 0,
            entry: 0,
            arg: 0,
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
        // SAFETY: the page is identity-mapped, writable, and only this code uses it; the code is
        // `size` bytes of hv's read-only data, and the parameters come after it.
        unsafe {
            ptr::copy_nonoverlapping(start as *const u8, base as *mut u8, size);
            ptr::write((base as usize + PARAMETERS) as *mut Parameters, parameters);
        }
        Ok(Self { page: base })
    }

    /// The start-up IPI's vector: the page's number.
    pub fn vector(&self) -> u8 {
        (self.page >> 12) as u8
    }

    /// Makes the next AP that starts call `entry(cpu)` on the stack that ends at `stack`.
    ///
    /// # Safety
    ///
    /// No AP runs the trampoline, and `stack` is the top of a stack, aligned to 16 bytes, that
    /// only that AP uses.
    pub unsafe fn prepare(&self, entry: Entry, cpu: &'static PerCpu, stack: u64) {
        let parameters = (self.page as usize + PARAMETERS) as *mut Parameters;
        // SAFETY: `install` wrote the parameters, and no AP reads them now.
        unsafe {
            (*parameters).stack = stack;
            (*parameters).entry = entry as usize as u64;
            (*parameters).arg = cpu as *const PerCpu as u64;
        }
    }
}
