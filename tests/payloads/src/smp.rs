// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The APs, which the BSP starts with INIT-SIPI-SIPI. Under hv, the root's INITs and SIPIs are
//! hv-level signals: hv intercepts the x2APIC ICR, and runs each CPU's INIT and SIPI state machine
//! (docs/PLAN.md section 4.3).
//!
//! An AP starts in real mode at the first byte of a trampoline page below 1 MiB. The trampoline
//! enters long mode on the BSP's page tables and jumps to `ap_virt64` in the image, where the AP
//! loads the payload's GDT and IDT, and enters x2APIC mode. It reports to the BSP through its
//! mailbox, runs every CPU's cases once the BSP lets it, reports their outcomes, and halts. The BSP
//! starts one AP at a time, so one page serves them all.

use core::arch::global_asm;
use core::cell::UnsafeCell;
use core::hint;
use core::mem::offset_of;
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, Ordering};

use crate::boot::Info;
use crate::cases;
use crate::cmdline::Env;
use crate::harness::{Harness, Summary};
use crate::{apic, idt, time, x86};

/// The most APs that the payload starts.
pub const APS: usize = 31;
/// An AP's mailbox states: it has started, the BSP lets it run the cases, and it has.
pub const ONLINE: u32 = 1;
const GO: u32 = 2;
pub const DONE: u32 = 3;
const STACK_SIZE: usize = 16 * 1024;
/// The ICR's INIT (level-triggered, asserted), and its SIPI, whose vector is the page number.
const INIT: u32 = 0xc500;
const SIPI: u32 = 0x0600;
/// Where the trampoline may go: conventional memory, from its second page up to the EBDA, which
/// starts at 0x9F000 at most.
const LOW_START: u64 = 0x1000;
const LOW_END: u64 = 0x9_f000;
/// The BIOS data area's EBDA segment, and its conventional memory size in KiB. Linux trusts either
/// only from 128 KiB up (reserve_bios_regions()).
const BDA_EBDA_SEGMENT: u64 = 0x40e;
const BDA_LOW_KIB: u64 = 0x413;
const BDA_MIN: u64 = 0x2_0000;
const PAGE: u64 = 0x1000;

/// The trampoline's parameters, at `ap_trampoline_params` in its page, which the BSP writes. The
/// trampoline reaches them through their offsets.
#[repr(C)]
struct Params {
    /// LGDT's operand: the limit, then the trampoline GDT's physical address.
    gdtr: [u16; 3],
    /// Far pointers (m16:32) to the 32-bit code and to the 64-bit code.
    far32: [u16; 3],
    far64: [u16; 3],
    _padding: u16,
    /// The BSP's CR3, which the trampoline loads in 32-bit mode, so the page tables must lie below
    /// 4 GiB.
    cr3: u32,
    /// The AP's mailbox, the top of its stack, and its entry in the image.
    index: u32,
    stack: u64,
    entry: u64,
}

/// The APs' mailboxes: the x2APIC ID that each AP reports, its state, and how many of its checks
/// passed, failed, and were skipped.
static IDS: [AtomicU32; APS] = [const { AtomicU32::new(0) }; APS];
static STATES: [AtomicU32; APS] = [const { AtomicU32::new(0) }; APS];
static OUTCOMES: [[AtomicU32; 3]; APS] = [const { [const { AtomicU32::new(0) }; 3] }; APS];

/// What the APs run with, which the BSP sets before it starts any.
static HV: AtomicBool = AtomicBool::new(false);
static BOOT: AtomicPtr<Info> = AtomicPtr::new(ptr::null_mut());

#[repr(C, align(16))]
struct Stacks(UnsafeCell<[[u8; STACK_SIZE]; APS]>);

// SAFETY: only the APs touch the stacks, each its own.
unsafe impl Sync for Stacks {}

static STACKS: Stacks = Stacks(UnsafeCell::new([[0; STACK_SIZE]; APS]));

unsafe extern "C" {
    static ap_trampoline: u8;
    static ap_trampoline32: u8;
    static ap_trampoline64: u8;
    static ap_trampoline_gdt: u8;
    static ap_trampoline_params: u8;
    static ap_trampoline_end: u8;
    static ap_virt64: u8;
}

/// The offset of the trampoline's `label`.
fn offset(label: *const u8) -> u64 {
    label as u64 - &raw const ap_trampoline as u64
}

/// The end of the conventional memory that the trampoline may use: the EBDA's start, or else the
/// end of conventional memory, as the BIOS data area gives them, with Linux's bounds. Under UEFI,
/// the BIOS data area may hold anything, which the bounds catch, and the memory map still decides
/// which pages are RAM.
fn low_end() -> u64 {
    // SAFETY: the BIOS data area lies in the first page, in RAM that the boot page tables map.
    let read = |address: u64| u64::from(unsafe { ptr::read_unaligned(address as *const u16) });
    let ends = [read(BDA_EBDA_SEGMENT) << 4, read(BDA_LOW_KIB) << 10];
    let end = ends
        .into_iter()
        .filter(|&end| end >= BDA_MIN)
        .fold(LOW_END, u64::min);
    end & !(PAGE - 1)
}

/// The trampoline, in its page.
pub struct Trampoline {
    page: u64,
}

impl Trampoline {
    /// Copies the trampoline to the highest page below the EBDA that the memory map says is RAM,
    /// away from the boot information, for APs that run in `env` with `boot`. Fails if no page is
    /// free, or if the page tables lie above 4 GiB, out of the trampoline's reach: the payload's
    /// don't, since they lie in its image, which loaders put below 4 GiB (its setup header lacks
    /// XLF_CAN_BE_LOADED_ABOVE_4G).
    pub fn new(env: Env, boot: &'static Info) -> Option<Self> {
        let cr3 = u32::try_from(x86::cr3()).ok()?;
        let cmdline = (boot.cmdline.as_ptr() as u64, boot.cmdline.len() as u64 + 1);
        let used = [(boot.address, boot.size), cmdline];
        let free = |page: u64| {
            let mut ram = boot.memory.regions().iter().filter(|r| r.is_ram());
            ram.any(|region| region.holds(page, PAGE))
                && used
                    .iter()
                    .all(|&(base, size)| base + size <= page || page + PAGE <= base)
        };
        let page = (LOW_START / PAGE..low_end() / PAGE)
            .rev()
            .map(|number| number * PAGE)
            .find(|&page| free(page))?;
        HV.store(env == Env::Hv, Ordering::Relaxed);
        BOOT.store(ptr::from_ref(boot).cast_mut(), Ordering::Relaxed);
        let len = offset(&raw const ap_trampoline_end);
        // SAFETY: the page is RAM below 1 MiB that nothing uses, which the boot page tables
        // identity-map, and the trampoline fits in it.
        unsafe {
            ptr::copy_nonoverlapping(&raw const ap_trampoline, page as *mut u8, len as usize)
        };
        let far = |label: *const u8, selector| {
            let code = page + offset(label);
            [code as u16, (code >> 16) as u16, selector]
        };
        let gdt = page + offset(&raw const ap_trampoline_gdt);
        let trampoline = Self { page };
        let params = trampoline.params();
        // SAFETY: the parameters lie in the page, and no AP runs the trampoline yet.
        unsafe {
            (*params).gdtr = [31, gdt as u16, (gdt >> 16) as u16];
            (*params).far32 = far(&raw const ap_trampoline32, 0x08);
            (*params).far64 = far(&raw const ap_trampoline64, 0x18);
            (*params).cr3 = cr3;
            (*params).entry = &raw const ap_virt64 as u64;
        }
        Some(trampoline)
    }

    /// The trampoline's SIPI vector.
    pub fn vector(&self) -> u32 {
        (self.page / PAGE) as u32
    }

    /// Readies the trampoline for the AP that gets mailbox `index`.
    pub fn prepare(&self, index: usize) {
        let params = self.params();
        let stack = STACKS.0.get() as u64 + ((index + 1) * STACK_SIZE) as u64;
        // SAFETY: the parameters lie in the page, and no AP runs the trampoline now.
        unsafe {
            (*params).index = index as u32;
            (*params).stack = stack;
        }
        STATES[index].store(0, Ordering::Release);
    }

    fn params(&self) -> *mut Params {
        (self.page + offset(&raw const ap_trampoline_params)) as *mut Params
    }
}

/// Starts the AP with the x2APIC ID `id` in `trampoline`, with the SDM's sequence (Vol. 3A,
/// section 11.4.4.1): INIT, 10 ms, SIPI, 200 us, and SIPI again. Returns whether the APIC took the
/// IPIs, and the PM timer timed the waits: a failure stops the sequence.
pub fn start(id: u32, trampoline: &Trampoline) -> bool {
    let sipi = SIPI | trampoline.vector();
    // SAFETY: INIT and SIPI start the AP in the trampoline, which leads it to its own stack.
    unsafe {
        apic::send(id, INIT).is_ok()
            && time::delay(10_000).is_ok()
            && apic::send(id, sipi).is_ok()
            && time::delay(200).is_ok()
            && apic::send(id, sipi).is_ok()
    }
}

/// Waits for the AP with mailbox `index` to reach `state`, for `us` microseconds at most.
pub fn reached(index: usize, state: u32, us: u64) -> bool {
    time::wait_for(us, || STATES[index].load(Ordering::Acquire) >= state)
}

/// The x2APIC ID that the AP with mailbox `index` reported, once it's online.
pub fn id(index: usize) -> u32 {
    IDS[index].load(Ordering::Relaxed)
}

/// Lets the AP with mailbox `index`, which is online, run the cases.
pub fn release(index: usize) {
    STATES[index].store(GO, Ordering::Release);
}

/// The outcomes of the AP with mailbox `index`, once it's done.
pub fn outcomes(index: usize) -> Summary {
    let [passed, failed, skipped] = OUTCOMES[index]
        .each_ref()
        .map(|count| count.load(Ordering::Relaxed));
    Summary {
        passed,
        failed,
        skipped,
    }
}

/// An AP's Rust entry, on its own stack, with its trampoline's physical address.
extern "C" fn ap_start(trampoline: u64) -> ! {
    idt::load();
    let params = (trampoline + offset(&raw const ap_trampoline_params)) as *const Params;
    // SAFETY: the BSP wrote the parameters before it started the AP.
    let index = unsafe { (*params).index } as usize;
    let id = apic::init().map_or(u32::MAX, |()| apic::id());
    IDS[index].store(id, Ordering::Relaxed);
    STATES[index].store(ONLINE, Ordering::Release);
    while STATES[index].load(Ordering::Acquire) != GO {
        hint::spin_loop();
    }
    let env = if HV.load(Ordering::Relaxed) {
        Env::Hv
    } else {
        Env::Native
    };
    // SAFETY: the BSP set the boot information, which is static, before it started any AP.
    let boot = unsafe { &*BOOT.load(Ordering::Relaxed) };
    let mut harness = Harness::new(env, boot, id, false);
    harness.run(cases::EVERY_CPU);
    let summary = harness.summary();
    let counts = [summary.passed, summary.failed, summary.skipped];
    for (count, value) in OUTCOMES[index].iter().zip(counts) {
        count.store(value, Ordering::Relaxed);
    }
    STATES[index].store(DONE, Ordering::Release);
    loop {
        x86::cli_hlt();
    }
}

global_asm!(
    r#"
    .section .text.trampoline, "ax"
    .code16
    .global ap_trampoline
ap_trampoline:
    /* EBX: the trampoline's physical address. */
    xor ebx, ebx
    mov bx, cs
    shl ebx, 4
    lgdt cs:[t_gdtr]
    mov eax, cr0
    and eax, ~(3 << 29)             /* CR0.CD and CR0.NW: INIT can leave the caches off */
    or eax, 1                       /* CR0.PE */
    mov cr0, eax
    jmp fword ptr cs:[t_far32]

    .code32
    .global ap_trampoline32
ap_trampoline32:
    mov ax, 0x10
    mov ds, ax
    mov es, ax
    mov ss, ax
    mov eax, [ebx + t_cr3]
    mov cr3, eax
    mov eax, cr4
    or eax, 1 << 5                  /* CR4.PAE */
    mov cr4, eax
    mov ecx, 0xc0000080             /* IA32_EFER */
    rdmsr
    or eax, 1 << 8                  /* EFER.LME */
    wrmsr
    mov eax, cr0
    or eax, 1 << 31                 /* CR0.PG */
    mov cr0, eax
    jmp fword ptr [ebx + t_far64]

    .code64
    .global ap_trampoline64
ap_trampoline64:
    mov ebx, ebx
    mov rsp, [rbx + t_stack]
    mov rdi, rbx
    jmp qword ptr [rbx + t_entry]

    .balign 8
    .global ap_trampoline_gdt
ap_trampoline_gdt:
    .quad 0
    .quad 0x00cf9b000000ffff        /* 0x08: 32-bit code, accessed */
    .quad 0x00cf93000000ffff        /* 0x10: data, accessed */
    .quad 0x00af9b000000ffff        /* 0x18: 64-bit code, accessed */
    .global ap_trampoline_params
ap_trampoline_params:
    .fill {params_size}, 1, 0
    .global ap_trampoline_end
ap_trampoline_end:

    .set t_params, ap_trampoline_params - ap_trampoline
    .set t_gdtr, t_params + {gdtr}
    .set t_far32, t_params + {far32}
    .set t_far64, t_params + {far64}
    .set t_cr3, t_params + {cr3}
    .set t_stack, t_params + {stack}
    .set t_entry, t_params + {entry}

    /* RDI: the trampoline's physical address. */
    .section .text.ap, "ax"
    .global ap_virt64
ap_virt64:
    lgdt [rip + boot_gdtr]
    lea rax, [rip + 2f]
    push 0x08
    push rax
    retfq
2:
    mov ax, 0x10
    mov ds, ax
    mov es, ax
    mov ss, ax
    xor eax, eax
    mov fs, ax
    mov gs, ax
    call {ap_start}
    ud2
"#,
    params_size = const size_of::<Params>(),
    gdtr = const offset_of!(Params, gdtr),
    far32 = const offset_of!(Params, far32),
    far64 = const offset_of!(Params, far64),
    cr3 = const offset_of!(Params, cr3),
    stack = const offset_of!(Params, stack),
    entry = const offset_of!(Params, entry),
    ap_start = sym ap_start,
);
