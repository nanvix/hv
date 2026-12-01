//! L2 payloads. They run in VMX non-root mode on the probe's EPT with the host's page tables, talk
//! to L1 through VMCALL, and must not call firmware, allocate, or panic.

use core::arch::asm;
use core::ptr::{read_volatile, write_volatile};
use core::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use crate::x86::{INJECT_HITS, NMI_HITS};

pub const HC_DONE: u64 = 0x6876_0001;
pub const HC_REPORT: u64 = 0x6876_0002;
pub const HC_TIMEOUT: u64 = 0x6876_0003;

pub type Entry = extern "sysv64" fn(u64) -> !;

/// 16-bit real-mode code (unrestricted guest and SIPI start): CPUID, HLT, then VMCALL with
/// EAX = 0xdeadbeef. CPUID is at IP 6, HLT at IP 8, VMCALL at IP 15.
pub const REAL_MODE_CODE: [u8; 20] = [
    0x66, 0xb8, 0x00, 0x00, 0x00, 0x00, // mov eax, 0
    0x0f, 0xa2, // cpuid
    0xf4, // hlt
    0x66, 0xb8, 0xef, 0xbe, 0xad, 0xde, // mov eax, 0xdeadbeef
    0x0f, 0x01, 0xc1, // vmcall
    0xeb, 0xfe, // jmp $
];

#[inline(always)]
pub fn vmcall(nr: u64, a: u64, b: u64) -> u64 {
    let ret: u64;
    // SAFETY: VMCALL exits to the probe's L1 host, which preserves the other registers.
    unsafe {
        asm!("vmcall", inlateout("rax") nr => ret, in("rdi") a, in("rsi") b, options(nostack))
    };
    ret
}

#[inline(always)]
fn tsc() -> u64 {
    let (lo, hi): (u32, u32);
    // SAFETY: RDTSC exiting is off in every probe VMCS.
    unsafe {
        asm!("rdtsc", out("eax") lo, out("edx") hi, options(nomem, nostack, preserves_flags))
    };
    u64::from(hi) << 32 | u64::from(lo)
}

#[inline(always)]
fn rdmsr(msr: u32) -> u64 {
    let (lo, hi): (u32, u32);
    // SAFETY: L1 either intercepts the MSR or passes it through to L0.
    unsafe { asm!("rdmsr", in("ecx") msr, out("eax") lo, out("edx") hi, options(nomem, nostack)) };
    u64::from(hi) << 32 | u64::from(lo)
}

#[inline(always)]
fn wrmsr(msr: u32, v: u64) {
    // SAFETY: L1 either intercepts the MSR or passes it through to L0.
    unsafe {
        asm!("wrmsr", in("ecx") msr, in("eax") v as u32, in("edx") (v >> 32) as u32, options(nostack))
    };
}

#[inline(always)]
fn outb(port: u16, v: u8) {
    // SAFETY: L1's I/O bitmap decides whether this reaches the device.
    unsafe { asm!("out dx, al", in("dx") port, in("al") v, options(nomem, nostack)) };
}

#[inline(always)]
fn inb(port: u16) -> u8 {
    let v: u8;
    // SAFETY: L1's I/O bitmap decides whether this reaches the device.
    unsafe { asm!("in al, dx", in("dx") port, out("al") v, options(nomem, nostack)) };
    v
}

fn done(a: u64, b: u64) -> ! {
    loop {
        vmcall(HC_DONE, a, b);
    }
}

fn spin_until(end: u64, cond: impl Fn() -> bool) -> bool {
    while tsc() < end {
        if cond() {
            return true;
        }
        core::hint::spin_loop();
    }
    cond()
}

/// CPUID (exits), HLT (exits), then VMCALL with the CPUID 0x4000_0000 EBX/ECX that L1 returned.
pub extern "sysv64" fn basic(_: u64) -> ! {
    #[allow(unused_unsafe)]
    // SAFETY: CPUID always exits to L1.
    let r = unsafe { core::arch::x86_64::__cpuid_count(0x4000_0000, 0) };
    // SAFETY: HLT exiting is on.
    unsafe { asm!("hlt", options(nomem, nostack)) };
    done(u64::from(r.ebx), u64::from(r.ecx))
}

#[repr(C)]
pub struct Spin {
    pub cycles: u64,
    pub flag: *const AtomicU32,
    pub flag_value: u32,
    pub halt: u32,
}

/// Optionally publishes `flag_value`, then spins (or halts) until the deadline and reports a
/// timeout. Tests expect an asynchronous VM exit first.
pub extern "sysv64" fn spin(arg: u64) -> ! {
    // SAFETY: L1 passes a pointer to a live `Spin`.
    let s = unsafe { &*(arg as *const Spin) };
    if !s.flag.is_null() {
        // SAFETY: L1 points `flag` at a live atomic.
        unsafe { (*s.flag).store(s.flag_value, Ordering::SeqCst) };
    }
    let end = tsc() + s.cycles;
    while tsc() < end {
        if s.halt != 0 {
            // SAFETY: HLT exiting is off in the tests that set `halt`; an exit wakes the guest.
            unsafe { asm!("hlt", options(nomem, nostack)) };
        } else {
            core::hint::spin_loop();
        }
    }
    loop {
        vmcall(HC_TIMEOUT, 0, 0);
    }
}

#[repr(C)]
pub struct EptArgs {
    pub a: u64,
    pub c: u64,
}

/// Reads page A three times (L1 remaps it between reads), then page C (EPT violation first).
pub extern "sysv64" fn ept(arg: u64) -> ! {
    // SAFETY: L1 passes a pointer to a live `EptArgs`.
    let p = unsafe { &*(arg as *const EptArgs) };
    for step in 1..=3 {
        // SAFETY: page A is mapped by L1's EPT.
        let v = unsafe { read_volatile(p.a as *const u64) };
        vmcall(HC_REPORT, v, step);
    }
    // SAFETY: L1 maps page C after the EPT violation.
    let v = unsafe { read_volatile(p.c as *const u64) };
    vmcall(HC_REPORT, v, 4);
    done(0, 0)
}

/// Reads one linear address forever, reporting each value (L1 edits the mapping between reads).
pub extern "sysv64" fn read_loop(addr: u64) -> ! {
    let mut step = 0;
    loop {
        // SAFETY: L1 maps `addr` in the guest page tables.
        let v = unsafe { read_volatile(addr as *const u64) };
        step += 1;
        vmcall(HC_REPORT, v, step);
    }
}

#[repr(C)]
pub struct MsrArgs {
    pub x2apic: u64,
    pub out: [u64; 7],
}

/// MSR accesses against L1's bitmap; results go to `out`.
pub extern "sysv64" fn msr(arg: u64) -> ! {
    let a = arg as *mut MsrArgs;
    // SAFETY: L1 passes a pointer to a live `MsrArgs`.
    unsafe {
        let x2apic = (*a).x2apic != 0;
        let out = &raw mut (*a).out;
        (*out)[0] = rdmsr(0x10);
        (*out)[1] = rdmsr(0x1b);
        (*out)[2] = rdmsr(0xc000_0080);
        (*out)[3] = rdmsr(0xc000_0103);
        (*out)[4] = rdmsr(0x277);
        wrmsr(0x277, (*out)[4]);
        (*out)[5] = if x2apic { rdmsr(0x802) } else { 0 };
        (*out)[6] = rdmsr(0x4000_0000);
    }
    done(0, 0)
}

/// Port I/O against L1's bitmaps: port 0x80 (intercepted), COM1 (passed through, then hidden),
/// and port 0xc000 (bitmap B, intercepted).
pub extern "sysv64" fn io(_: u64) -> ! {
    outb(0x80, 0x42);
    for &b in b"[L2] hello from L2 through COM1 passthrough\n" {
        let mut spins = 0u32;
        while inb(0x3fd) & 0x20 == 0 && spins < 100_000 {
            spins += 1;
        }
        outb(0x3f8, b);
    }
    let lsr = inb(0x3fd);
    let hi = inb(0xc000);
    vmcall(HC_REPORT, u64::from(lsr), u64::from(hi));
    outb(0x3f8, b'X');
    done(0, 0)
}

#[repr(C)]
pub struct Lapic {
    pub x2apic: u64,
    pub base: u64,
    pub dest: u64,
    pub icr: u64,
    pub cycles: u64,
}

/// Reads the LAPIC ID and version through the passed-through xAPIC page or x2APIC MSRs.
pub extern "sysv64" fn lapic_read(arg: u64) -> ! {
    // SAFETY: L1 passes a pointer to a live `Lapic`.
    let l = unsafe { &*(arg as *const Lapic) };
    let (id, ver) = if l.x2apic != 0 {
        (rdmsr(0x802), rdmsr(0x803))
    } else {
        // SAFETY: L1's EPT maps the xAPIC page uncached.
        unsafe {
            (
                u64::from(read_volatile((l.base + 0x20) as *const u32)),
                u64::from(read_volatile((l.base + 0x30) as *const u32)),
            )
        }
    };
    done(id, ver)
}

/// Sends an IPI to itself through the passed-through LAPIC, then spins (an exit is expected).
pub extern "sysv64" fn self_ipi(arg: u64) -> ! {
    // SAFETY: L1 passes a pointer to a live `Lapic`.
    let l = unsafe { &*(arg as *const Lapic) };
    if l.x2apic != 0 {
        wrmsr(0x830, l.dest << 32 | l.icr);
    } else {
        // SAFETY: L1's EPT maps the xAPIC page uncached.
        unsafe {
            write_volatile((l.base + 0x310) as *mut u32, (l.dest as u32) << 24);
            write_volatile((l.base + 0x300) as *mut u32, l.icr as u32);
        }
    }
    let end = tsc() + l.cycles;
    spin_until(end, || false);
    loop {
        vmcall(HC_TIMEOUT, 0, 0);
    }
}

/// STI (L1 sees an interrupt-window exit and injects a vector), then waits for an injected NMI.
pub extern "sysv64" fn inject(cycles: u64) -> ! {
    let i0 = INJECT_HITS.load(Ordering::SeqCst);
    let n0 = NMI_HITS.load(Ordering::SeqCst);
    // SAFETY: the guest IDT is the probe IDT, which handles the injected vectors.
    unsafe { asm!("sti", "nop", options(nomem, nostack)) };
    let got_intr = spin_until(tsc() + cycles, || INJECT_HITS.load(Ordering::SeqCst) > i0);
    vmcall(HC_REPORT, u64::from(got_intr), 1);
    let got_nmi = spin_until(tsc() + cycles, || NMI_HITS.load(Ordering::SeqCst) > n0);
    done(u64::from(got_intr), u64::from(got_nmi))
}

/// UD2 with a zero-limit IDT and no exception exiting: #UD, #GP, #DF, then a triple fault.
pub extern "sysv64" fn triple(_: u64) -> ! {
    // SAFETY: deliberately faults inside L2.
    unsafe { asm!("ud2", options(noreturn)) }
}

#[repr(C)]
pub struct Barrier {
    pub expected: u32,
    pub arrived: AtomicU32,
    pub left: AtomicU32,
    pub counter: AtomicU64,
    pub iters: u64,
    pub cycles: u64,
}

/// All participants meet inside L2 (proving they run concurrently), hammer a shared counter,
/// and meet again before reporting.
pub extern "sysv64" fn barrier(arg: u64) -> ! {
    // SAFETY: L1 passes a pointer to a live `Barrier`.
    let b = unsafe { &*(arg as *const Barrier) };
    let end = tsc() + b.cycles;
    b.arrived.fetch_add(1, Ordering::SeqCst);
    if !spin_until(end, || b.arrived.load(Ordering::SeqCst) >= b.expected) {
        loop {
            vmcall(HC_TIMEOUT, u64::from(b.arrived.load(Ordering::SeqCst)), 1);
        }
    }
    for _ in 0..b.iters {
        b.counter.fetch_add(1, Ordering::SeqCst);
    }
    b.left.fetch_add(1, Ordering::SeqCst);
    if !spin_until(end, || b.left.load(Ordering::SeqCst) >= b.expected) {
        loop {
            vmcall(HC_TIMEOUT, u64::from(b.left.load(Ordering::SeqCst)), 2);
        }
    }
    done(b.counter.load(Ordering::SeqCst), 0)
}

/// Keeps state in registers and on the stack across a VMCS migration between CPUs.
pub extern "sysv64" fn migrate(seed: u64) -> ! {
    let r1 = vmcall(HC_REPORT, seed, 1);
    let acc = seed.wrapping_mul(31).wrapping_add(r1);
    vmcall(HC_REPORT, acc, 2);
    done(acc, 0)
}

/// Writes the reset-control register (0xcf9) from L2 with the port passed through.
pub extern "sysv64" fn cf9_reset(_: u64) -> ! {
    outb(0xcf9, 0x02);
    outb(0xcf9, 0x06);
    let end = tsc() + 1_000_000_000;
    spin_until(end, || false);
    done(0xcf9, 0)
}
