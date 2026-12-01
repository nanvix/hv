//! x86-64 primitives: CPUID, MSRs, control registers, port I/O, the probe IDT with its handlers,
//! per-CPU GDT/TSS, and the LAPIC.
//!
//! Fault-tolerant instructions load a resume address into R10 and `FIXUP_MAGIC` into R11. If the
//! instruction raises #UD or #GP, the probe's handlers resume at R10 with the vector in R11.

use core::arch::{asm, global_asm};
use core::sync::atomic::{AtomicU64, Ordering};

use crate::mem::Global;

pub const FIXUP_MAGIC: u64 = 0x5afe_c0de;

pub const VEC_SELF_IPI: u8 = 0xed;
pub const VEC_TIMER: u8 = 0xee;
pub const VEC_INJECT: u8 = 0xef;

pub const CR0_PE: u64 = 1 << 0;
pub const CR0_ET: u64 = 1 << 4;
pub const CR0_PG: u64 = 1 << 31;
pub const CR4_VMXE: u64 = 1 << 13;
pub const CR4_OSXSAVE: u64 = 1 << 18;

pub const MSR_APIC_BASE: u32 = 0x1b;
pub const MSR_PAT: u32 = 0x277;
pub const MSR_EFER: u32 = 0xc000_0080;
pub const MSR_FS_BASE: u32 = 0xc000_0100;
pub const MSR_GS_BASE: u32 = 0xc000_0101;

pub static NMI_HITS: AtomicU64 = AtomicU64::new(0);
pub static TIMER_HITS: AtomicU64 = AtomicU64::new(0);
pub static IPI_HITS: AtomicU64 = AtomicU64::new(0);
pub static INJECT_HITS: AtomicU64 = AtomicU64::new(0);
static ORIG_UD: AtomicU64 = AtomicU64::new(0);
static ORIG_GP: AtomicU64 = AtomicU64::new(0);

pub fn cpuid(leaf: u32, sub: u32) -> [u32; 4] {
    #[allow(unused_unsafe)]
    // SAFETY: CPUID exists on every x86-64 CPU.
    let r = unsafe { core::arch::x86_64::__cpuid_count(leaf, sub) };
    [r.eax, r.ebx, r.ecx, r.edx]
}

/// # Safety
/// The MSR must exist; use [`rdmsr_safe`] otherwise.
pub unsafe fn rdmsr(msr: u32) -> u64 {
    let (lo, hi): (u32, u32);
    // SAFETY: guaranteed by the caller.
    unsafe {
        asm!("rdmsr", in("ecx") msr, out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags))
    };
    u64::from(hi) << 32 | u64::from(lo)
}

/// # Safety
/// The MSR must exist and the write must not break the firmware's assumptions.
pub unsafe fn wrmsr(msr: u32, value: u64) {
    // SAFETY: guaranteed by the caller.
    unsafe {
        asm!("wrmsr", in("ecx") msr, in("eax") value as u32, in("edx") (value >> 32) as u32,
            options(nostack, preserves_flags))
    };
}

/// RDMSR that returns `None` on #GP. Requires the probe IDT.
pub fn rdmsr_safe(msr: u32) -> Option<u64> {
    let (lo, hi): (u32, u32);
    let tag: u64;
    // SAFETY: a #GP resumes at label 2 through the probe IDT.
    unsafe {
        asm!(
            "lea r10, [rip + 2f]",
            "mov r11d, {magic}",
            "rdmsr",
            "2:",
            magic = const FIXUP_MAGIC,
            in("ecx") msr,
            out("eax") lo,
            out("edx") hi,
            out("r10") _,
            out("r11") tag,
        );
    }
    (tag == FIXUP_MAGIC).then(|| u64::from(hi) << 32 | u64::from(lo))
}

/// WRMSR that returns `false` on #GP. Requires the probe IDT.
///
/// # Safety
/// The write must not break the firmware's assumptions.
pub unsafe fn wrmsr_safe(msr: u32, value: u64) -> bool {
    let tag: u64;
    // SAFETY: a #GP resumes at label 2 through the probe IDT.
    unsafe {
        asm!(
            "lea r10, [rip + 2f]",
            "mov r11d, {magic}",
            "wrmsr",
            "2:",
            magic = const FIXUP_MAGIC,
            in("ecx") msr,
            in("eax") value as u32,
            in("edx") (value >> 32) as u32,
            out("r10") _,
            out("r11") tag,
        );
    }
    tag == FIXUP_MAGIC
}

macro_rules! read_cr {
    ($name:ident, $reg:literal) => {
        pub fn $name() -> u64 {
            let v: u64;
            // SAFETY: reading a control register has no side effects at CPL0.
            unsafe { asm!(concat!("mov {}, ", $reg), out(reg) v, options(nomem, nostack, preserves_flags)) };
            v
        }
    };
}
read_cr!(cr0, "cr0");
read_cr!(cr3, "cr3");
read_cr!(cr4, "cr4");

/// # Safety
/// The value must keep the firmware's execution environment valid.
pub unsafe fn write_cr0(v: u64) {
    // SAFETY: guaranteed by the caller.
    unsafe { asm!("mov cr0, {}", in(reg) v, options(nostack, preserves_flags)) };
}

/// # Safety
/// The value must keep the firmware's execution environment valid.
pub unsafe fn write_cr4(v: u64) {
    // SAFETY: guaranteed by the caller.
    unsafe { asm!("mov cr4, {}", in(reg) v, options(nostack, preserves_flags)) };
}

pub fn rflags() -> u64 {
    let v: u64;
    // SAFETY: reads RFLAGS through the stack.
    unsafe { asm!("pushfq", "pop {}", out(reg) v, options(preserves_flags)) };
    v
}

pub fn rdtsc() -> u64 {
    let (lo, hi): (u32, u32);
    // SAFETY: RDTSC is unprivileged and side-effect free.
    unsafe {
        asm!("rdtsc", out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags))
    };
    u64::from(hi) << 32 | u64::from(lo)
}

pub fn xgetbv(index: u32) -> u64 {
    let (lo, hi): (u32, u32);
    // SAFETY: callers enable CR4.OSXSAVE first.
    unsafe {
        asm!("xgetbv", in("ecx") index, out("eax") lo, out("edx") hi, options(nomem, nostack))
    };
    u64::from(hi) << 32 | u64::from(lo)
}

/// # Safety
/// CR4.OSXSAVE must be set and the value valid for XCR0.
pub unsafe fn xsetbv(index: u32, v: u64) {
    // SAFETY: guaranteed by the caller.
    unsafe {
        asm!("xsetbv", in("ecx") index, in("eax") v as u32, in("edx") (v >> 32) as u32, options(nostack))
    };
}

/// # Safety
/// The port must be safe to access.
pub unsafe fn outb(port: u16, v: u8) {
    // SAFETY: guaranteed by the caller.
    unsafe {
        asm!("out dx, al", in("dx") port, in("al") v, options(nomem, nostack, preserves_flags))
    };
}

/// # Safety
/// The port must be safe to access.
pub unsafe fn inb(port: u16) -> u8 {
    let v: u8;
    // SAFETY: guaranteed by the caller.
    unsafe {
        asm!("in al, dx", in("dx") port, out("al") v, options(nomem, nostack, preserves_flags))
    };
    v
}

/// # Safety
/// The port must be safe to access.
pub unsafe fn outl(port: u16, v: u32) {
    // SAFETY: guaranteed by the caller.
    unsafe {
        asm!("out dx, eax", in("dx") port, in("eax") v, options(nomem, nostack, preserves_flags))
    };
}

/// # Safety
/// The port must be safe to access.
pub unsafe fn inl(port: u16) -> u32 {
    let v: u32;
    // SAFETY: guaranteed by the caller.
    unsafe {
        asm!("in eax, dx", in("dx") port, out("eax") v, options(nomem, nostack, preserves_flags))
    };
    v
}

pub fn interrupts_enabled() -> bool {
    rflags() & (1 << 9) != 0
}

/// # Safety
/// Interrupts must be safe to mask.
pub unsafe fn cli() {
    // SAFETY: guaranteed by the caller.
    unsafe { asm!("cli", options(nomem, nostack)) };
}

/// # Safety
/// The IDT must handle every interrupt that may be pending.
pub unsafe fn sti() {
    // SAFETY: guaranteed by the caller.
    unsafe { asm!("sti", options(nomem, nostack)) };
}

/// Lets one pending interrupt reach the host IDT, then masks interrupts again.
///
/// # Safety
/// The IDT must handle every interrupt that may be pending.
pub unsafe fn interrupt_window() {
    // SAFETY: guaranteed by the caller.
    unsafe { asm!("sti", "nop", "cli", options(nomem, nostack)) };
}

/// Executes IRETQ to the next instruction, which ends the NMI blocking left by an NMI VM exit.
pub fn unblock_nmi() {
    // SAFETY: builds a same-privilege IRET frame that returns to label 2 on the current stack.
    unsafe {
        asm!(
            "mov {t}, ss",
            "push {t}",
            "lea {t}, [rsp + 8]",
            "push {t}",
            "pushfq",
            "mov {t}, cs",
            "push {t}",
            "lea {t}, [rip + 2f]",
            "push {t}",
            "iretq",
            "2:",
            t = out(reg) _,
        )
    };
}

macro_rules! read_seg {
    ($name:ident, $reg:literal) => {
        pub fn $name() -> u16 {
            let v: u16;
            // SAFETY: reading a segment selector has no side effects.
            unsafe { asm!(concat!("mov {0:x}, ", $reg), out(reg) v, options(nomem, nostack, preserves_flags)) };
            v
        }
    };
}
read_seg!(cs, "cs");
read_seg!(ss, "ss");
read_seg!(ds, "ds");
read_seg!(es, "es");
read_seg!(fs, "fs");
read_seg!(gs, "gs");

#[repr(C, packed)]
#[derive(Clone, Copy, Default)]
pub struct DescPtr {
    pub limit: u16,
    pub base: u64,
}

pub fn sgdt() -> DescPtr {
    let mut d = DescPtr::default();
    // SAFETY: SGDT stores the GDTR into `d`.
    unsafe { asm!("sgdt [{}]", in(reg) &raw mut d, options(nostack, preserves_flags)) };
    d
}

pub fn sidt() -> DescPtr {
    let mut d = DescPtr::default();
    // SAFETY: SIDT stores the IDTR into `d`.
    unsafe { asm!("sidt [{}]", in(reg) &raw mut d, options(nostack, preserves_flags)) };
    d
}

/// # Safety
/// `d` must describe a valid GDT that contains the current selectors.
pub unsafe fn lgdt(d: &DescPtr) {
    // SAFETY: guaranteed by the caller.
    unsafe {
        asm!("lgdt [{}]", in(reg) d as *const DescPtr, options(readonly, nostack, preserves_flags))
    };
}

/// # Safety
/// `d` must describe a valid IDT.
pub unsafe fn lidt(d: &DescPtr) {
    // SAFETY: guaranteed by the caller.
    unsafe {
        asm!("lidt [{}]", in(reg) d as *const DescPtr, options(readonly, nostack, preserves_flags))
    };
}

#[repr(C, align(4096))]
struct IdtPage([u64; 512]);

static IDT: Global<IdtPage> = Global::new(IdtPage([0; 512]));
static IDT_PTR: Global<DescPtr> = Global::new(DescPtr { limit: 0, base: 0 });

unsafe extern "C" {
    fn probe_isr_gp();
    fn probe_isr_ud();
    fn probe_isr_nmi();
    fn probe_isr_timer();
    fn probe_isr_ipi();
    fn probe_isr_inject();
}

global_asm!(
    ".globl probe_isr_gp",
    "probe_isr_gp:",
    "    cmp r11, {magic}",
    "    jne 1f",
    "    mov r11d, 13",
    "    mov [rsp + 8], r10",
    "    add rsp, 8",
    "    iretq",
    "1:  jmp qword ptr [rip + {orig_gp}]",
    ".globl probe_isr_ud",
    "probe_isr_ud:",
    "    cmp r11, {magic}",
    "    jne 1f",
    "    mov r11d, 6",
    "    mov [rsp], r10",
    "    iretq",
    "1:  jmp qword ptr [rip + {orig_ud}]",
    ".globl probe_isr_nmi",
    "probe_isr_nmi:",
    "    lock inc qword ptr [rip + {nmi}]",
    "    iretq",
    ".globl probe_isr_inject",
    "probe_isr_inject:",
    "    lock inc qword ptr [rip + {inject}]",
    "    iretq",
    ".globl probe_isr_timer",
    "probe_isr_timer:",
    "    lock inc qword ptr [rip + {timer}]",
    "    jmp probe_eoi_iret",
    ".globl probe_isr_ipi",
    "probe_isr_ipi:",
    "    lock inc qword ptr [rip + {ipi}]",
    "probe_eoi_iret:",
    "    push rax",
    "    push rcx",
    "    push rdx",
    "    mov ecx, 0x1b",
    "    rdmsr",
    "    test eax, 0x400",
    "    jnz 2f",
    "    and eax, 0xfffff000",
    "    mov dword ptr [rax + 0xb0], 0",
    "    jmp 3f",
    "2:  mov ecx, 0x80b",
    "    xor eax, eax",
    "    xor edx, edx",
    "    wrmsr",
    "3:  pop rdx",
    "    pop rcx",
    "    pop rax",
    "    iretq",
    magic = const FIXUP_MAGIC,
    orig_gp = sym ORIG_GP,
    orig_ud = sym ORIG_UD,
    nmi = sym NMI_HITS,
    inject = sym INJECT_HITS,
    timer = sym TIMER_HITS,
    ipi = sym IPI_HITS,
);

fn gate_offset(idt: *const u64, vector: usize) -> u64 {
    // SAFETY: `idt` points at 256 16-byte gates.
    let (lo, hi) = unsafe { (*idt.add(vector * 2), *idt.add(vector * 2 + 1)) };
    (lo & 0xffff) | ((lo >> 32) & 0xffff_0000) | (hi << 32)
}

fn set_gate(idt: *mut u64, vector: u8, handler: u64) {
    let sel = u64::from(cs());
    let lo = (handler & 0xffff) | (sel << 16) | (0x8e00 << 32) | ((handler & 0xffff_0000) << 32);
    // SAFETY: `idt` points at 256 16-byte gates.
    unsafe {
        *idt.add(usize::from(vector) * 2) = lo;
        *idt.add(usize::from(vector) * 2 + 1) = handler >> 32;
    }
}

/// Copies the firmware IDT and installs the probe's handlers (BSP, once).
pub fn build_idt() {
    let cur = sidt();
    let idt = IDT.get().cast::<u64>();
    let bytes = (usize::from(cur.limit) + 1).min(4096);
    // SAFETY: copies the live firmware IDT into the probe's page-sized IDT.
    unsafe { core::ptr::copy_nonoverlapping(cur.base as *const u8, idt.cast::<u8>(), bytes) };
    ORIG_UD.store(gate_offset(idt, 6), Ordering::Relaxed);
    ORIG_GP.store(gate_offset(idt, 13), Ordering::Relaxed);
    set_gate(idt, 2, probe_isr_nmi as *const () as u64);
    set_gate(idt, 6, probe_isr_ud as *const () as u64);
    set_gate(idt, 13, probe_isr_gp as *const () as u64);
    set_gate(idt, VEC_TIMER, probe_isr_timer as *const () as u64);
    set_gate(idt, VEC_SELF_IPI, probe_isr_ipi as *const () as u64);
    set_gate(idt, VEC_INJECT, probe_isr_inject as *const () as u64);
    // SAFETY: single writer during start-up.
    unsafe {
        *IDT_PTR.get() = DescPtr {
            limit: 4095,
            base: idt as u64,
        }
    };
}

pub fn load_idt() {
    // SAFETY: the probe IDT keeps every firmware gate and adds the probe's handlers.
    unsafe { lidt(&*IDT_PTR.get()) };
}

pub fn idt_base() -> u64 {
    IDT.get() as u64
}

#[derive(Clone, Copy, Default)]
pub struct CpuTables {
    pub gdt_base: u64,
    pub gdt_limit: u16,
    pub tr: u16,
    pub tss: u64,
}

/// Copies the current GDT into `page`, appends a 64-bit TSS (VM exits need a non-null TR), and
/// loads both. The copy keeps every firmware descriptor, so the live selectors stay valid.
///
/// # Safety
/// `page` must be a probe-owned page that stays allocated for the rest of the boot.
pub unsafe fn install_gdt_tss(page: u64) -> CpuTables {
    let cur = sgdt();
    let len = usize::from(cur.limit) + 1;
    assert!(len <= 0x700, "firmware GDT too large");
    let tss = page + 0x800;
    let idx = len.div_ceil(8);
    let lo = 0x67
        | ((tss & 0xffff) << 16)
        | (((tss >> 16) & 0xff) << 32)
        | (0x89 << 40)
        | (((tss >> 24) & 0xff) << 56);
    let limit = ((idx + 2) * 8 - 1) as u16;
    // SAFETY: `page` is probe-owned; the new GDT is a superset of the live one.
    unsafe {
        core::ptr::write_bytes(page as *mut u8, 0, 4096);
        core::ptr::copy_nonoverlapping(cur.base as *const u8, page as *mut u8, len);
        *((tss + 0x66) as *mut u16) = 0x68;
        let gdt = page as *mut u64;
        *gdt.add(idx) = lo;
        *gdt.add(idx + 1) = tss >> 32;
        lgdt(&DescPtr { limit, base: page });
        asm!("ltr {0:x}", in(reg) (idx * 8) as u16, options(nostack, preserves_flags));
    }
    CpuTables {
        gdt_base: page,
        gdt_limit: limit,
        tr: (idx * 8) as u16,
        tss,
    }
}

/// Reloads a GDT/TSS installed earlier by [`install_gdt_tss`] (VM exits leave the GDTR limit at
/// 0xffff, and MP Services restores whatever GDTR an AP had when its last procedure returned).
///
/// # Safety
/// `t` must come from [`install_gdt_tss`] on this CPU.
pub unsafe fn reload_gdt_tss(t: &CpuTables) {
    // SAFETY: the tables are probe-owned; clearing the busy bit lets LTR run again.
    unsafe {
        let desc = (t.gdt_base + u64::from(t.tr) + 5) as *mut u8;
        *desc = 0x89;
        lgdt(&DescPtr {
            limit: t.gdt_limit,
            base: t.gdt_base,
        });
        asm!("ltr {0:x}", in(reg) t.tr, options(nostack, preserves_flags));
    }
}

pub const APIC_ID: u32 = 0x20;
pub const APIC_VERSION: u32 = 0x30;
pub const APIC_TPR: u32 = 0x80;
pub const APIC_EOI: u32 = 0xb0;
pub const APIC_IRR: u32 = 0x200;
pub const APIC_ISR: u32 = 0x100;
pub const APIC_LVT_TIMER: u32 = 0x320;
pub const APIC_TIMER_INIT: u32 = 0x380;
pub const APIC_TIMER_DIV: u32 = 0x3e0;

pub const ICR_NMI: u32 = 4 << 8;
pub const ICR_INIT: u32 = 5 << 8;
pub const ICR_SIPI: u32 = 6 << 8;
pub const ICR_ASSERT: u32 = 1 << 14;

#[derive(Clone, Copy)]
pub struct Lapic {
    pub x2apic: bool,
    pub base: u64,
}

impl Lapic {
    pub fn current() -> Self {
        // SAFETY: IA32_APIC_BASE exists on every CPU with a LAPIC.
        let v = unsafe { rdmsr(MSR_APIC_BASE) };
        Self {
            x2apic: v & (1 << 10) != 0,
            base: v & 0x000f_ffff_ffff_f000,
        }
    }

    pub fn read(&self, reg: u32) -> u32 {
        if self.x2apic {
            // SAFETY: x2APIC register MSRs exist in x2APIC mode.
            unsafe { rdmsr(0x800 + (reg >> 4)) as u32 }
        } else {
            // SAFETY: the xAPIC page is identity-mapped MMIO.
            unsafe { core::ptr::read_volatile((self.base + u64::from(reg)) as *const u32) }
        }
    }

    pub fn write(&self, reg: u32, v: u32) {
        if self.x2apic {
            // SAFETY: x2APIC register MSRs exist in x2APIC mode.
            unsafe { wrmsr(0x800 + (reg >> 4), u64::from(v)) }
        } else {
            // SAFETY: the xAPIC page is identity-mapped MMIO.
            unsafe { core::ptr::write_volatile((self.base + u64::from(reg)) as *mut u32, v) }
        }
    }

    pub fn id(&self) -> u32 {
        let v = self.read(APIC_ID);
        if self.x2apic { v } else { v >> 24 }
    }

    pub fn eoi(&self) {
        self.write(APIC_EOI, 0);
    }

    pub fn send_ipi(&self, dest: u32, icr_low: u32) {
        if self.x2apic {
            // SAFETY: the x2APIC ICR is a 64-bit MSR.
            unsafe { wrmsr(0x830, u64::from(dest) << 32 | u64::from(icr_low)) };
        } else {
            self.write(0x310, dest << 24);
            self.write(0x300, icr_low);
            let mut spins = 0u32;
            while self.read(0x300) & (1 << 12) != 0 && spins < 1_000_000 {
                spins += 1;
                core::hint::spin_loop();
            }
        }
    }

    pub fn irr_bit(&self, vector: u8) -> bool {
        let reg = APIC_IRR + u32::from(vector / 32) * 0x10;
        self.read(reg) & (1 << (vector % 32)) != 0
    }

    pub fn isr_bit(&self, vector: u8) -> bool {
        let reg = APIC_ISR + u32::from(vector / 32) * 0x10;
        self.read(reg) & (1 << (vector % 32)) != 0
    }
}

/// The current CPU's APIC ID from CPUID (works before and after an x2APIC switch).
pub fn apic_id() -> u32 {
    if cpuid(0, 0)[0] >= 0xb && cpuid(0xb, 0)[1] != 0 {
        cpuid(0xb, 0)[3]
    } else {
        cpuid(1, 0)[1] >> 24
    }
}
