// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SVM's instructions, the VMCB fields that the probe uses (AMD64 APM Vol. 2, Appendix B), and the
//! nested page tables. Every page is a static in the first GiB, which the probe's page tables
//! identity-map, so a page's virtual address is its physical one.

use core::arch::{asm, global_asm};
use core::ptr;

// The VMCB's control area.
pub const CR_WRITES: usize = 0x002;
pub const EXCEPTIONS: usize = 0x008;
pub const MISC1: usize = 0x00c;
pub const MISC2: usize = 0x010;
pub const IOPM_BASE: usize = 0x040;
pub const MSRPM_BASE: usize = 0x048;
pub const TSC_OFFSET: usize = 0x050;
pub const ASID: usize = 0x058;
pub const TLB_CONTROL: usize = 0x05c;
pub const INT_CTL: usize = 0x060;
pub const EXIT_CODE: usize = 0x070;
pub const EXIT_INFO1: usize = 0x078;
pub const EXIT_INFO2: usize = 0x080;
pub const EXIT_INT_INFO: usize = 0x088;
pub const NP_ENABLE: usize = 0x090;
pub const EVENT_INJ: usize = 0x0a8;
pub const N_CR3: usize = 0x0b0;
pub const NRIP: usize = 0x0c8;
/// The number of instruction bytes fetched, followed by up to 15 of them (decode assists).
pub const FETCHED: usize = 0x0d0;
// The VMCB's state save area: segments and descriptor tables take 16 bytes each (selector,
// attributes, limit, base).
pub const ES: usize = 0x400;
pub const CS: usize = 0x410;
pub const SS: usize = 0x420;
pub const DS: usize = 0x430;
pub const GDTR: usize = 0x460;
pub const IDTR: usize = 0x480;
pub const EFER: usize = 0x4d0;
pub const CR4: usize = 0x548;
pub const CR3: usize = 0x550;
pub const CR0: usize = 0x558;
pub const DR7: usize = 0x560;
pub const DR6: usize = 0x568;
pub const RFLAGS: usize = 0x570;
pub const RIP: usize = 0x578;
pub const RSP: usize = 0x5d8;
pub const LSTAR: usize = 0x608;
pub const KERNEL_GS_BASE: usize = 0x620;
pub const G_PAT: usize = 0x668;

// The intercepts in MISC1 and MISC2.
pub const INTR: u32 = 1 << 0;
pub const VINTR: u32 = 1 << 4;
pub const CPUID: u32 = 1 << 18;
pub const HLT: u32 = 1 << 24;
pub const IOIO: u32 = 1 << 27;
pub const SHUTDOWN: u32 = 1 << 31;
pub const VMRUN: u32 = 1 << 0;
pub const VMMCALL: u32 = 1 << 1;

// INT_CTL's fields: a virtual interrupt's request, priority (19:16), and vector (39:32), and whether
// L2's RFLAGS.IF masks only virtual interrupts, leaving physical ones to L1's.
pub const V_IRQ: u64 = 1 << 8;
pub const V_INTR_MASKING: u64 = 1 << 24;

// Exit codes.
pub const EXIT_CR3_WRITE: u64 = 0x13;
pub const EXIT_INTR: u64 = 0x60;
pub const EXIT_VINTR: u64 = 0x64;
pub const EXIT_CPUID: u64 = 0x72;
pub const EXIT_HLT: u64 = 0x78;
pub const EXIT_IOIO: u64 = 0x7b;
pub const EXIT_NPF: u64 = 0x400;
pub const EXIT_INVALID: u64 = u64::MAX;

/// The 2 MiB of guest-physical memory at 128 MiB, which the nested tables map in 4 KiB pages.
pub const SMALL: u64 = 0x0800_0000;
/// The last 2 MiB of the first GiB, which the nested tables leave unmapped.
pub const HOLE: u64 = 0x3fe0_0000;

#[repr(C, align(4096))]
pub struct Page([u8; 4096]);

const ZERO: Page = Page([0; 4096]);

pub static mut HSAVE: Page = ZERO;
pub static mut VMCB: Page = ZERO;
pub static mut SCRATCH: [Page; 2] = [ZERO, ZERO];
static mut IOPM: [Page; 3] = [ZERO, ZERO, ZERO];
static mut MSRPM: [Page; 2] = [ZERO, ZERO];
/// The nested tables: a PML4, a PDPT, a PD that maps the first GiB, and a PT for [`SMALL`].
static mut NPT: [Page; 4] = [ZERO, ZERO, ZERO, ZERO];
/// A page directory of 32-bit paging for L2 outside long mode.
static mut PD32: Page = ZERO;

/// A pointer to a static page's first byte.
pub fn page<T>(page: *mut T) -> *mut u8 {
    page.cast()
}

/// A VMCB, by its address.
#[derive(Clone, Copy)]
pub struct Vmcb(pub *mut u8);

impl Vmcb {
    pub fn pa(self) -> u64 {
        self.0 as u64
    }

    pub fn set<T: Copy>(self, field: usize, value: T) {
        // SAFETY: `field` is one of the constants above, a naturally aligned field in the VMCB's
        // page.
        unsafe { ptr::write_volatile(self.0.add(field).cast(), value) };
    }

    pub fn get<T: Copy>(self, field: usize) -> T {
        // SAFETY: as in `set`.
        unsafe { ptr::read_volatile(self.0.add(field).cast()) }
    }

    pub fn clear(self) {
        // SAFETY: a VMCB is a page.
        unsafe { ptr::write_bytes(self.0, 0, 4096) };
    }
}

unsafe extern "C" {
    /// Runs the guest of the VMCB at physical address `vmcb` until it exits. RSP, RAX, and L1's
    /// segments come back from the host save area; the guest leaves its values in the other general
    /// registers, so this saves and restores the callee-saved ones.
    fn svm_vmrun(vmcb: u64);
}

global_asm!(
    r#"
    .section .text
    .global svm_vmrun
svm_vmrun:
    push rbx
    push rbp
    push r12
    push r13
    push r14
    push r15
    mov rax, rdi
    vmrun rax
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbp
    pop rbx
    ret
"#
);

/// Runs `vmcb`'s guest until it exits, which leaves GIF clear.
pub fn vmrun(vmcb: Vmcb) {
    // SAFETY: `probes::run` set EFER.SVME and VM_HSAVE_PA, and `vmcb` is a page that holds a VMCB.
    unsafe { svm_vmrun(vmcb.pa()) };
}

/// Runs `vmcb`'s guest until it exits, then sets GIF again.
pub fn run(vmcb: Vmcb) {
    vmrun(vmcb);
    stgi();
}

pub fn stgi() {
    // SAFETY: setting GIF lets in interrupts, which L1's RFLAGS.IF masks but where a check expects
    // one and L1's IDT handles it, and NMIs, which nothing raises.
    unsafe { asm!("stgi", options(nomem, nostack)) };
}

pub fn clgi() {
    // SAFETY: clearing GIF only holds interrupts back.
    unsafe { asm!("clgi", options(nomem, nostack)) };
}

pub fn vmload(vmcb: Vmcb) {
    // SAFETY: `vmcb` holds state that VMSAVE stored, or the probe's changes to its MSR fields.
    unsafe { asm!("vmload rax", in("rax") vmcb.pa(), options(nostack)) };
}

pub fn vmsave(vmcb: Vmcb) {
    // SAFETY: VMSAVE writes only `vmcb`'s page.
    unsafe { asm!("vmsave rax", in("rax") vmcb.pa(), options(nostack)) };
}

/// Invalidates the TLB entries for guest-virtual `address` in `asid`.
pub fn invlpga(address: u64, asid: u32) {
    // SAFETY: invalidating TLB entries affects only how fast translations are.
    unsafe { asm!("invlpga rax, ecx", in("rax") address, in("ecx") asid, options(nostack)) };
}

/// Fills the I/O permission map, so that every port exits, and returns it and the MSR permission
/// map, which intercepts nothing.
pub fn maps() -> (u64, u64) {
    let iopm = page(&raw mut IOPM);
    // SAFETY: the map is 3 pages.
    unsafe { ptr::write_bytes(iopm, 0xff, 3 * 4096) };
    (iopm as u64, page(&raw mut MSRPM) as u64)
}

/// Builds the nested tables, which map the first GiB to itself in 2 MiB pages, user-accessible as
/// every guest access is, but for [`HOLE`], and map [`SMALL`] in 4 KiB pages. Returns the PML4's
/// address.
pub fn npt() -> u64 {
    let base = page(&raw mut NPT) as u64;
    let [pml4, pdpt, pd, pt] = [0, 1, 2, 3].map(|i| (base + 4096 * i) as *mut u64);
    // SAFETY: the 4 tables are NPT's pages, which nothing else uses.
    unsafe {
        pml4.write(pdpt as u64 | 0x07);
        pdpt.write(pd as u64 | 0x07);
        for i in 0..512u64 {
            pd.add(i as usize).write((i << 21) | 0x87);
            pt.add(i as usize).write((SMALL + 4096 * i) | 0x07);
        }
        pd.add((SMALL >> 21) as usize).write(pt as u64 | 0x07);
        pd.add((HOLE >> 21) as usize).write(0);
    }
    base
}

/// Builds [`PD32`], which maps the first GiB to itself in 4 MiB pages, and returns its address,
/// which lies below 4 GiB.
pub fn pd32() -> u64 {
    let pd = page(&raw mut PD32).cast::<u32>();
    for i in 0..256u32 {
        // SAFETY: PD32 holds 1024 entries, which only L2's 32-bit paging uses.
        unsafe { pd.add(i as usize).write(i << 22 | 0x83) }; // present, writable, 4 MiB
    }
    pd as u64
}

/// Maps guest-physical [`SMALL`] to `host` in the nested tables, without invalidating any TLB.
pub fn remap_small(host: u64) {
    let pt = (page(&raw mut NPT) as u64 + 3 * 4096) as *mut u64;
    // SAFETY: `pt` is NPT's PT, which maps SMALL's first page with its entry 0.
    unsafe { pt.write(host | 0x07) };
}
