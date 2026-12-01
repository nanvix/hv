//! Nested-VMX checks that run on the calling CPU (the BSP or an AP) and record their outcomes.

use core::fmt;
use core::mem::MaybeUninit;
use core::ptr::{read_volatile, write_volatile};

use crate::ept::{Ept, RWX};
use crate::guest::{self, HC_DONE, HC_REPORT};
use crate::mem::{self, Global};
use crate::report::{self, Item, MAX_CPUS};
use crate::vmx::{self, Caps, Exit, Vm, VmxError, entry, exit, f, pin, proc, proc2, reason, seg};
use crate::x86::{self, Lapic};

pub struct PerCpu {
    pub index: usize,
    pub vpid: u16,
    pub vmxon: u64,
    pub vmcs: u64,
    pub msr_bitmap: u64,
    pub io_a: u64,
    pub io_b: u64,
    pub gdt: u64,
    pub stack_top: u64,
    pub tables: x86::CpuTables,
}

impl PerCpu {
    const EMPTY: Self = Self {
        index: 0,
        vpid: 0,
        vmxon: 0,
        vmcs: 0,
        msr_bitmap: 0,
        io_a: 0,
        io_b: 0,
        gdt: 0,
        stack_top: 0,
        tables: x86::CpuTables {
            gdt_base: 0,
            gdt_limit: 0,
            tr: 0,
            tss: 0,
        },
    };
}

pub struct Ctx {
    pub caps: Caps,
    pub ept: Ept,
    pub tsc_khz: u64,
    pub low_page: u64,
    pub ram_top: u64,
    pub ncpus: usize,
    pub apic_ids: [u32; MAX_CPUS],
}

static CTX: Global<MaybeUninit<Ctx>> = Global::new(MaybeUninit::uninit());
static CPUS: Global<[PerCpu; MAX_CPUS]> = Global::new([PerCpu::EMPTY; MAX_CPUS]);

/// Publishes the probe context and allocates per-CPU resources (BSP, before any AP work).
pub fn init(ctx: Ctx) {
    let n = ctx.ncpus;
    // SAFETY: single-threaded start-up; APs only read these after MP Services hands them work.
    unsafe {
        (*CTX.get()).write(ctx);
        for (i, c) in (*CPUS.get()).iter_mut().enumerate().take(n) {
            *c = PerCpu {
                index: i,
                vpid: (i + 1) as u16,
                vmxon: mem::alloc(1),
                vmcs: mem::alloc(1),
                msr_bitmap: mem::alloc(1),
                io_a: mem::alloc(1),
                io_b: mem::alloc(1),
                gdt: mem::alloc(1),
                stack_top: mem::alloc(4) + 4 * mem::PAGE - 8,
                tables: x86::CpuTables::default(),
            };
        }
    }
}

pub fn ctx() -> &'static Ctx {
    // SAFETY: `init` runs before any reader.
    unsafe { (*CTX.get()).assume_init_ref() }
}

/// Returns the calling CPU's index (its MP Services processor number).
pub fn my_index() -> usize {
    let c = ctx();
    let id = x86::apic_id();
    c.apic_ids[..c.ncpus]
        .iter()
        .position(|&a| a == id)
        .unwrap_or(0)
}

/// Loads the probe IDT and a private GDT/TSS on the calling CPU and returns its state.
pub fn enter_cpu() -> &'static mut PerCpu {
    x86::load_idt();
    let i = my_index();
    // SAFETY: each CPU only touches its own entry.
    let cpu = unsafe { &mut (*CPUS.get())[i] };
    if cpu.tables.gdt_base == cpu.gdt {
        // SAFETY: the tables were installed on this CPU by an earlier call.
        unsafe { x86::reload_gdt_tss(&cpu.tables) };
    } else {
        // SAFETY: the GDT page is probe-owned and never freed.
        cpu.tables = unsafe { x86::install_gdt_tss(cpu.gdt) };
    }
    cpu
}

/// Sets the CR0/CR4 fixed bits and executes VMXON. Returns IA32_FEATURE_CONTROL.
pub fn vmx_enable(c: &Ctx, cpu: &PerCpu) -> Result<u64, VmxError> {
    let fc = x86::rdmsr_safe(0x3a).unwrap_or(0);
    // SAFETY: lock VMX-outside-SMX on if firmware left the MSR unlocked; the fixed bits are what
    // VMX operation requires; the VMXON page is probe-owned.
    unsafe {
        if fc & 1 == 0 {
            x86::wrmsr_safe(0x3a, fc | 0b101);
        }
        x86::write_cr0((x86::cr0() | c.caps.cr0_fixed0) & c.caps.cr0_fixed1);
        x86::write_cr4((x86::cr4() | c.caps.cr4_fixed0 | x86::CR4_VMXE) & c.caps.cr4_fixed1);
        write_volatile(cpu.vmxon as *mut u32, c.caps.revision());
    }
    vmx::vmxon(cpu.vmxon).map(|()| fc)
}

pub fn vmx_disable() {
    let _ = vmx::vmxoff();
    // SAFETY: VMX operation has ended, so CR4.VMXE may be cleared; the tables are this CPU's.
    unsafe { x86::write_cr4(x86::cr4() & !x86::CR4_VMXE) };
    let i = my_index();
    // SAFETY: each CPU only touches its own entry; VM exits left the GDTR/IDTR limits at 0xffff.
    unsafe {
        let t = (*CPUS.get())[i].tables;
        x86::lgdt(&x86::DescPtr {
            limit: t.gdt_limit,
            base: t.gdt_base,
        });
    }
    x86::load_idt();
}

#[derive(Clone, Copy)]
pub struct Cfg {
    pub pin: u32,
    pub proc: u32,
    pub proc2: u32,
    pub exit: u32,
    pub entry: u32,
    pub exc_bitmap: u32,
    pub eptp: u64,
}

impl Cfg {
    pub fn new(c: &Ctx) -> Self {
        Self {
            pin: pin::EXT_INTR | pin::NMI,
            proc: proc::HLT | proc::IO_BITMAPS | proc::MSR_BITMAPS | proc::SECONDARY,
            proc2: proc2::EPT | proc2::VPID | proc2::UNRESTRICTED,
            exit: exit::HOST_64
                | exit::SAVE_PAT
                | exit::LOAD_PAT
                | exit::SAVE_EFER
                | exit::LOAD_EFER,
            entry: entry::LOAD_PAT | entry::LOAD_EFER,
            exc_bitmap: u32::MAX,
            eptp: c.ept.eptp(),
        }
    }
}

pub enum Mode {
    Long { rip: u64, cr3: u64, rflags: u64 },
    Real { cs_base: u64 },
}

pub fn long(entry: guest::Entry) -> Mode {
    Mode::Long {
        rip: entry as usize as u64,
        cr3: x86::cr3(),
        rflags: 2,
    }
}

/// Controls after applying the capability MSRs.
#[derive(Clone, Copy)]
pub struct Applied {
    pub pin: u32,
    pub proc: u32,
    pub proc2: u32,
    pub exit: u32,
    pub entry: u32,
}

pub fn w(field: u32, v: u64) {
    if let Err(e) = vmx::vmwrite(field, v) {
        crate::log!("vmwrite {field:#06x} <- {v:#x}: {e}");
    }
}

fn r(field: u32) -> u64 {
    vmx::vmread(field).unwrap_or(u64::MAX)
}

/// Makes `vmcs` current and fills in controls, host state, and guest state for `mode`.
pub fn load(c: &Ctx, cpu: &PerCpu, vmcs: u64, cfg: &Cfg, mode: &Mode) -> Result<Applied, VmxError> {
    let caps = &c.caps;
    mem::fill(vmcs, 0);
    // SAFETY: probe-owned VMCS page.
    unsafe { write_volatile(vmcs as *mut u32, caps.revision()) };
    vmx::vmclear(vmcs)?;
    vmx::vmptrld(vmcs)?;
    let long = matches!(mode, Mode::Long { .. });
    let a = Applied {
        pin: vmx::adjust(caps.pin, cfg.pin),
        proc: vmx::adjust(caps.proc, cfg.proc),
        proc2: vmx::adjust(caps.proc2, cfg.proc2),
        exit: vmx::adjust(caps.exit, cfg.exit),
        entry: vmx::adjust(caps.entry, cfg.entry | if long { entry::IA32E } else { 0 }),
    };
    w(f::PIN, a.pin.into());
    w(f::PROC, a.proc.into());
    w(f::PROC2, a.proc2.into());
    w(f::EXIT, a.exit.into());
    w(f::ENTRY, a.entry.into());
    w(f::EXC_BITMAP, cfg.exc_bitmap.into());
    for field in [
        f::PF_MASK,
        f::PF_MATCH,
        f::CR3_TARGET_COUNT,
        f::EXIT_MSR_STORE_COUNT,
        f::EXIT_MSR_LOAD_COUNT,
        f::ENTRY_MSR_LOAD_COUNT,
        f::ENTRY_INTR_INFO,
        f::CR0_MASK,
        f::CR4_MASK,
        f::CR0_SHADOW,
        f::CR4_SHADOW,
        f::TSC_OFFSET,
    ] {
        w(field, 0);
    }
    mem::fill(cpu.msr_bitmap, 0xff);
    mem::fill(cpu.io_a, 0xff);
    mem::fill(cpu.io_b, 0xff);
    w(f::IO_BITMAP_A, cpu.io_a);
    w(f::IO_BITMAP_B, cpu.io_b);
    w(f::MSR_BITMAP, cpu.msr_bitmap);
    if a.proc2 & proc2::EPT != 0 {
        w(f::EPTP, cfg.eptp);
    }
    if a.proc2 & proc2::VPID != 0 {
        w(f::VPID, cpu.vpid.into());
    }
    host_state(caps, cpu);
    match *mode {
        Mode::Long { rip, cr3, rflags } => guest_long(caps, cpu, rip, cr3, rflags),
        Mode::Real { cs_base } => guest_real(caps, cs_base),
    }
    flush(caps, cpu.vpid, cfg.eptp);
    Ok(a)
}

/// Rewrites the host-state area for the calling CPU (after a VMCS moves between CPUs).
pub fn host_state(caps: &Caps, cpu: &PerCpu) {
    w(f::HOST_CR0, x86::cr0());
    w(f::HOST_CR3, x86::cr3());
    w(f::HOST_CR4, x86::cr4());
    for (field, sel) in [
        (f::HOST_ES_SEL, x86::es()),
        (f::HOST_CS_SEL, x86::cs()),
        (f::HOST_SS_SEL, x86::ss()),
        (f::HOST_DS_SEL, x86::ds()),
        (f::HOST_FS_SEL, x86::fs()),
        (f::HOST_GS_SEL, x86::gs()),
    ] {
        w(field, u64::from(sel & 0xfff8));
    }
    w(f::HOST_TR_SEL, cpu.tables.tr.into());
    // SAFETY: FS/GS base MSRs exist on every x86-64 CPU.
    unsafe {
        w(f::HOST_FS_BASE, x86::rdmsr(x86::MSR_FS_BASE));
        w(f::HOST_GS_BASE, x86::rdmsr(x86::MSR_GS_BASE));
    }
    w(f::HOST_TR_BASE, cpu.tables.tss);
    w(f::HOST_GDTR_BASE, cpu.tables.gdt_base);
    w(f::HOST_IDTR_BASE, x86::idt_base());
    w(f::HOST_SYSENTER_CS, 0);
    w(f::HOST_SYSENTER_ESP, 0);
    w(f::HOST_SYSENTER_EIP, 0);
    // SAFETY: PAT and EFER exist on every x86-64 CPU.
    unsafe {
        if vmx::allowed(caps.exit, exit::LOAD_PAT) {
            w(f::HOST_PAT, x86::rdmsr(x86::MSR_PAT));
        }
        if vmx::allowed(caps.exit, exit::LOAD_EFER) {
            w(f::HOST_EFER, x86::rdmsr(x86::MSR_EFER));
        }
    }
}

fn guest_seg(s: u32, sel: u16, base: u64, limit: u32, ar: u32) {
    w(f::GUEST_SEL + 2 * s, sel.into());
    w(f::GUEST_BASE + 2 * s, base);
    w(f::GUEST_LIMIT + 2 * s, limit.into());
    w(f::GUEST_AR + 2 * s, ar.into());
}

fn guest_common(caps: &Caps, efer: u64, pat: u64) {
    w(f::LINK_PTR, u64::MAX);
    w(f::GUEST_DEBUGCTL, 0);
    if vmx::allowed(caps.entry, entry::LOAD_PAT) {
        w(f::GUEST_PAT, pat);
    }
    if vmx::allowed(caps.entry, entry::LOAD_EFER) {
        w(f::GUEST_EFER, efer);
    }
    for field in [
        f::GUEST_SYSENTER_CS,
        f::GUEST_SYSENTER_ESP,
        f::GUEST_SYSENTER_EIP,
        f::GUEST_INTERRUPTIBILITY,
        f::GUEST_ACTIVITY,
        f::GUEST_PENDING_DBG,
    ] {
        w(field, 0);
    }
}

/// A 64-bit guest that shares the host's segments, page tables, and IDT.
fn guest_long(caps: &Caps, cpu: &PerCpu, rip: u64, cr3: u64, rflags: u64) {
    w(f::GUEST_CR0, x86::cr0());
    w(f::GUEST_CR3, cr3);
    w(f::GUEST_CR4, x86::cr4());
    w(f::GUEST_DR7, 0x400);
    w(f::GUEST_RSP, cpu.stack_top);
    w(f::GUEST_RIP, rip);
    w(f::GUEST_RFLAGS, rflags);
    guest_seg(seg::CS, x86::cs(), 0, u32::MAX, 0xa09b);
    for (s, sel) in [
        (seg::ES, x86::es()),
        (seg::SS, x86::ss()),
        (seg::DS, x86::ds()),
        (seg::FS, x86::fs()),
        (seg::GS, x86::gs()),
    ] {
        guest_seg(
            s,
            sel,
            0,
            u32::MAX,
            if sel == 0 { 0x1_0000 } else { 0xc093 },
        );
    }
    guest_seg(seg::LDTR, 0, 0, 0, 0x1_0000);
    guest_seg(seg::TR, cpu.tables.tr, cpu.tables.tss, 0x67, 0x8b);
    w(f::GUEST_GDTR_BASE, cpu.tables.gdt_base);
    w(f::GUEST_GDTR_LIMIT, cpu.tables.gdt_limit.into());
    w(f::GUEST_IDTR_BASE, x86::idt_base());
    w(f::GUEST_IDTR_LIMIT, 0xfff);
    // SAFETY: PAT and EFER exist on every x86-64 CPU.
    let (efer, pat) = unsafe { (x86::rdmsr(x86::MSR_EFER), x86::rdmsr(x86::MSR_PAT)) };
    guest_common(caps, efer, pat);
}

/// A real-mode guest (CR0.PE = CR0.PG = 0, which needs unrestricted guest) at `cs_base`:0.
pub fn guest_real(caps: &Caps, cs_base: u64) {
    let cr0 = ((caps.cr0_fixed0 & !(x86::CR0_PE | x86::CR0_PG)) | x86::CR0_ET) & caps.cr0_fixed1;
    w(f::GUEST_CR0, cr0);
    w(f::GUEST_CR3, 0);
    w(f::GUEST_CR4, caps.cr4_fixed0 & caps.cr4_fixed1);
    w(f::GUEST_DR7, 0x400);
    w(f::GUEST_RSP, 0);
    w(f::GUEST_RIP, 0);
    w(f::GUEST_RFLAGS, 2);
    guest_seg(seg::CS, (cs_base >> 4) as u16, cs_base, 0xffff, 0x9b);
    for s in [seg::ES, seg::SS, seg::DS, seg::FS, seg::GS] {
        guest_seg(s, 0, 0, 0xffff, 0x93);
    }
    guest_seg(seg::LDTR, 0, 0, 0xffff, 0x1_0000);
    guest_seg(seg::TR, 0, 0, 0xffff, 0x8b);
    w(f::GUEST_GDTR_BASE, 0);
    w(f::GUEST_GDTR_LIMIT, 0xffff);
    w(f::GUEST_IDTR_BASE, 0);
    w(f::GUEST_IDTR_LIMIT, 0xffff);
    guest_common(caps, 0, 0x0007_0406_0007_0406);
}

/// Drops translations cached by earlier tests on this CPU.
fn flush(caps: &Caps, vpid: u16, eptp: u64) {
    if caps.ept_vpid_has(26) {
        let _ = vmx::invept(2, 0);
    } else if caps.ept_vpid_has(25) {
        let _ = vmx::invept(1, eptp);
    }
    if caps.ept_vpid_has(42) {
        let _ = vmx::invvpid(2, 0, 0);
    } else if caps.ept_vpid_has(41) {
        let _ = vmx::invvpid(1, vpid, 0);
    }
}

#[derive(Clone, Copy)]
pub enum Event {
    Call(u64, u64, u64),
    Exit(Exit),
    Error(VmxError),
}

impl fmt::Display for Event {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Call(nr, a, b) => write!(f, "vmcall {nr:#x}({a:#x}, {b:#x})"),
            Self::Exit(e) => write!(f, "{e}"),
            Self::Error(e) => write!(f, "VM entry failed: {e}"),
        }
    }
}

#[derive(Default)]
pub struct Counts {
    pub cpuid: u32,
    pub hlt: u32,
}

pub const SIG_EBX: u32 = u32::from_le_bytes(*b"hvpr");
pub const SIG_ECX: u32 = u32::from_le_bytes(*b"obe!");

fn emulate_cpuid(vm: &mut Vm) {
    let (leaf, sub) = (vm.regs.rax as u32, vm.regs.rcx as u32);
    let res = if leaf == 0x4000_0000 {
        [0x4000_0000, SIG_EBX, SIG_ECX, 0]
    } else {
        x86::cpuid(leaf, sub)
    };
    vm.regs.rax = res[0].into();
    vm.regs.rbx = res[1].into();
    vm.regs.rcx = res[2].into();
    vm.regs.rdx = res[3].into();
}

/// Runs the guest, emulating CPUID and skipping HLT, until a VMCALL or any other exit.
pub fn step(vm: &mut Vm, n: &mut Counts) -> Event {
    loop {
        let e = match vm.run() {
            Ok(e) => e,
            Err(err) => return Event::Error(err),
        };
        if e.entry_failed() {
            return Event::Exit(e);
        }
        match e.basic() {
            reason::CPUID => {
                emulate_cpuid(vm);
                vm.skip(&e);
                n.cpuid += 1;
            }
            reason::HLT => {
                vm.skip(&e);
                n.hlt += 1;
            }
            reason::VMCALL => {
                vm.skip(&e);
                return Event::Call(vm.regs.rax, vm.regs.rdi, vm.regs.rsi);
            }
            _ => return Event::Exit(e),
        }
    }
}

/// Expects `HC_REPORT(value, step)` and returns the value.
fn expect_report(vm: &mut Vm, n: &mut Counts, want: u64) -> Result<u64, Event> {
    match step(vm, n) {
        Event::Call(HC_REPORT, v, s) if s == want => Ok(v),
        ev => Err(ev),
    }
}

pub fn ms(c: &Ctx, ms: u64) -> u64 {
    c.tsc_khz * ms
}

fn us(c: &Ctx, cycles: u64) -> u64 {
    cycles * 1000 / c.tsc_khz.max(1)
}

macro_rules! try_load {
    ($i:expr, $item:expr, $e:expr) => {
        match $e {
            Ok(a) => a,
            Err(err) => return report::fail($i, $item, format_args!("VMCS setup failed: {err}")),
        }
    };
}

pub fn entry64(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    let a = try_load!(
        i,
        Item::Entry64,
        load(c, cpu, cpu.vmcs, &Cfg::new(c), &long(guest::basic))
    );
    let mut vm = Vm::new(0);
    let mut n = Counts::default();
    let need = proc2::EPT | proc2::VPID;
    match step(&mut vm, &mut n) {
        Event::Call(HC_DONE, b, cx)
            if n.cpuid == 1
                && n.hlt == 1
                && b == SIG_EBX.into()
                && cx == SIG_ECX.into()
                && a.proc2 & need == need =>
        {
            report::pass(
                i,
                Item::Entry64,
                format_args!(
                    "CPUID, HLT and VMCALL exits with EPT and VPID (proc2={:#x})",
                    a.proc2
                ),
            )
        }
        ev => report::fail(
            i,
            Item::Entry64,
            format_args!("{ev}; cpuid={} hlt={} proc2={:#x}", n.cpuid, n.hlt, a.proc2),
        ),
    }
}

pub fn real_mode(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    let code = c.low_page;
    let a = try_load!(
        i,
        Item::RealMode,
        load(
            c,
            cpu,
            cpu.vmcs,
            &Cfg::new(c),
            &Mode::Real { cs_base: code }
        )
    );
    if a.proc2 & proc2::UNRESTRICTED == 0 {
        return report::skip(
            i,
            Item::RealMode,
            format_args!("unrestricted guest unavailable"),
        );
    }
    let mut vm = Vm::new(0);
    let mut n = Counts::default();
    match step(&mut vm, &mut n) {
        Event::Call(rax, _, _) if rax as u32 == 0xdead_beef && n.cpuid == 1 && n.hlt == 1 => {
            report::pass(
                i,
                Item::RealMode,
                format_args!(
                    "CR0={:#x} CS.base={:#x}: CPUID, HLT and VMCALL exits from real mode",
                    r(f::GUEST_CR0),
                    r(f::GUEST_BASE + 2 * seg::CS)
                ),
            )
        }
        ev => report::fail(
            i,
            Item::RealMode,
            format_args!("{ev}; cpuid={} hlt={}", n.cpuid, n.hlt),
        ),
    }
}

const PAT_A: u64 = 0xaaaa_aaaa_aaaa_aaaa;
const PAT_B: u64 = 0xbbbb_bbbb_bbbb_bbbb;
const PAT_C: u64 = 0xcccc_cccc_cccc_cccc;

fn page_with(pattern: u64) -> u64 {
    let p = mem::alloc(1);
    // SAFETY: freshly allocated probe page.
    unsafe { write_volatile(p as *mut u64, pattern) };
    p
}

struct EptRun {
    v1: u64,
    v2: u64,
    v3: u64,
    inv: Result<(), VmxError>,
    violation: Exit,
    v4: u64,
}

/// EPT violation, EPT remap + INVEPT, and every advertised INVEPT type.
pub fn ept(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    let mut ept = Ept::identity(c.ram_top);
    let (pa, pb, pc) = (page_with(PAT_A), page_with(PAT_B), page_with(PAT_C));
    ept.unmap_4k(pc);
    let args = guest::EptArgs { a: pa, c: pc };
    let mut cfg = Cfg::new(c);
    cfg.eptp = ept.eptp();
    try_load!(
        i,
        Item::InveptRemap,
        load(c, cpu, cpu.vmcs, &cfg, &long(guest::ept))
    );
    let single = c.caps.ept_vpid_has(25);
    let invept = |eptp| {
        if single {
            vmx::invept(1, eptp)
        } else {
            vmx::invept(2, 0)
        }
    };
    let mut vm = Vm::new(&raw const args as u64);
    let mut n = Counts::default();
    let mut run = || -> Result<EptRun, Event> {
        let v1 = expect_report(&mut vm, &mut n, 1)?;
        ept.map_4k(pa, pb, RWX);
        let v2 = expect_report(&mut vm, &mut n, 2)?;
        let inv = invept(ept.eptp());
        let v3 = expect_report(&mut vm, &mut n, 3)?;
        let violation = match step(&mut vm, &mut n) {
            Event::Exit(x) if x.basic() == reason::EPT_VIOLATION => {
                ept.map_4k(pc, pc, RWX);
                x
            }
            ev => return Err(ev),
        };
        let v4 = expect_report(&mut vm, &mut n, 4)?;
        Ok(EptRun {
            v1,
            v2,
            v3,
            inv,
            violation,
            v4,
        })
    };
    match run() {
        Ok(EptRun {
            v1,
            v2,
            v3,
            inv,
            violation: x,
            v4,
        }) => {
            report::check(
                i,
                Item::EptViolation,
                x.gpa == pc && x.qual & 1 != 0 && v4 == PAT_C,
                format_args!(
                    "gpa={:#x} qual={:#x}; read after fix-up={v4:#x}",
                    x.gpa, x.qual
                ),
            );
            report::check(
                i,
                Item::InveptRemap,
                v1 == PAT_A && v3 == PAT_B && inv.is_ok(),
                format_args!(
                    "before={v1:#x} after-remap-no-invept={v2:#x} ({}) after-invept={v3:#x} invept={inv:?}",
                    if v2 == PAT_A { "stale" } else { "fresh" }
                ),
            );
        }
        Err(ev) => report::fail(i, Item::InveptRemap, format_args!("{ev}")),
    }
    let mut ok = true;
    let mut any = false;
    for (ty, bit, name) in [(1u64, 25u32, "single-context"), (2, 26, "all-context")] {
        if c.caps.ept_vpid_has(bit) {
            any = true;
            let res = vmx::invept(ty, ept.eptp());
            ok &= res.is_ok();
            crate::log!("INVEPT cpu{i} type {ty} ({name}): {res:?}");
        }
    }
    let bogus = vmx::invept(0, ept.eptp());
    report::check(
        i,
        Item::InveptTypes,
        any && ok,
        format_args!("advertised types succeed; unadvertised type 0 -> {bogus:?}"),
    );
}

/// Every advertised INVVPID type, and stale-translation removal through guest page tables.
pub fn vpid(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    if !c.caps.ept_vpid_has(32) {
        report::skip(i, Item::InvvpidTypes, format_args!("INVVPID not supported"));
        return report::skip(i, Item::InvvpidRemap, format_args!("INVVPID not supported"));
    }
    let host_pml4 = x86::cr3() & 0x000f_ffff_ffff_f000;
    let pml4 = mem::alloc(1);
    // SAFETY: copies the live firmware PML4 into a probe page; the lower levels stay shared.
    let slot = unsafe {
        core::ptr::copy_nonoverlapping(host_pml4 as *const u8, pml4 as *mut u8, 4096);
        (1..256).find(|&s| read_volatile((pml4 as *const u64).add(s)) == 0)
    };
    let Some(slot) = slot else {
        return report::skip(i, Item::InvvpidRemap, format_args!("no free PML4 slot"));
    };
    let (pdpt, pd, pt) = (mem::alloc(1), mem::alloc(1), mem::alloc(1));
    let (pa, pb) = (page_with(PAT_A), page_with(PAT_B));
    let pte = pt as *mut u64;
    // SAFETY: probe-owned guest page tables.
    unsafe {
        write_volatile((pml4 as *mut u64).add(slot), pdpt | 3);
        write_volatile(pdpt as *mut u64, pd | 3);
        write_volatile(pd as *mut u64, pt | 3);
        write_volatile(pte, pa | 3);
    }
    let lin = (slot as u64) << 39;
    let mode = Mode::Long {
        rip: guest::read_loop as *const () as u64,
        cr3: pml4,
        rflags: 2,
    };
    try_load!(
        i,
        Item::InvvpidRemap,
        load(c, cpu, cpu.vmcs, &Cfg::new(c), &mode)
    );
    let mut vm = Vm::new(lin);
    let mut n = Counts::default();
    let mut step_no = 1;
    let mut cur = pa;
    match expect_report(&mut vm, &mut n, step_no) {
        Ok(PAT_A) => {}
        Ok(v) => return report::fail(i, Item::InvvpidRemap, format_args!("first read {v:#x}")),
        Err(ev) => return report::fail(i, Item::InvvpidRemap, format_args!("{ev}")),
    }
    let (mut types_ok, mut fresh_ok, mut any) = (true, true, false);
    for (ty, bit, name) in [
        (0u64, 40u32, "individual-address"),
        (1, 41, "single-context"),
        (2, 42, "all-context"),
        (3, 43, "single-context-retaining-globals"),
    ] {
        if !c.caps.ept_vpid_has(bit) {
            crate::log!("INVVPID cpu{i} type {ty} ({name}): not advertised");
            continue;
        }
        any = true;
        let next = if cur == pa { pb } else { pa };
        let want = if next == pa { PAT_A } else { PAT_B };
        // SAFETY: probe-owned guest PTE.
        unsafe { write_volatile(pte, next | 3) };
        step_no += 1;
        let before = expect_report(&mut vm, &mut n, step_no);
        let res = vmx::invvpid(ty, cpu.vpid, lin);
        step_no += 1;
        let after = expect_report(&mut vm, &mut n, step_no);
        types_ok &= res.is_ok();
        fresh_ok &= matches!(after, Ok(v) if v == want);
        crate::log!(
            "INVVPID cpu{i} type {ty} ({name}): {res:?}; read before={} after={}",
            Val(&before),
            Val(&after)
        );
        if before.is_err() || after.is_err() {
            fresh_ok = false;
            break;
        }
        cur = next;
    }
    report::check(
        i,
        Item::InvvpidTypes,
        any && types_ok,
        format_args!("advertised types executed"),
    );
    report::check(
        i,
        Item::InvvpidRemap,
        any && fresh_ok,
        format_args!("guest sees the new PTE after each INVVPID type"),
    );
}

struct Val<'a>(&'a Result<u64, Event>);

impl fmt::Display for Val<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Ok(v) => write!(f, "{v:#x}"),
            Err(ev) => write!(f, "[{ev}]"),
        }
    }
}

fn msr_bitmap_clear(bitmap: u64, msr: u32, write: bool) {
    let (base, idx) = match msr {
        0..0x2000 => (0u64, msr),
        0xc000_0000..0xc000_2000 => (0x400, msr - 0xc000_0000),
        _ => return,
    };
    let byte = bitmap + base + if write { 0x800 } else { 0 } + u64::from(idx / 8);
    // SAFETY: `byte` lies inside the probe-owned MSR bitmap page.
    unsafe { *(byte as *mut u8) &= !(1 << (idx % 8)) };
}

pub fn io_passthrough(cpu: &PerCpu, port: u16) {
    io_bitmap_set(cpu, port, false);
}

fn io_bitmap_set(cpu: &PerCpu, port: u16, intercept: bool) {
    let (page, idx) = if port < 0x8000 {
        (cpu.io_a, port)
    } else {
        (cpu.io_b, port - 0x8000)
    };
    let byte = (page + u64::from(idx / 8)) as *mut u8;
    // SAFETY: `byte` lies inside a probe-owned I/O bitmap page.
    unsafe {
        if intercept {
            *byte |= 1 << (idx % 8);
        } else {
            *byte &= !(1 << (idx % 8));
        }
    }
}

const FAKE_APIC_BASE: u64 = 0x1234_5678_9abc_def0;
const FAKE_TSC_AUX: u64 = 0x55aa;
const FAKE_HV_MSR: u64 = 0x4000;

pub fn msr_bitmap(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    let lapic = Lapic::current();
    try_load!(
        i,
        Item::MsrBitmap,
        load(c, cpu, cpu.vmcs, &Cfg::new(c), &long(guest::msr))
    );
    for msr in [0x10, 0x277, 0xc000_0080] {
        msr_bitmap_clear(cpu.msr_bitmap, msr, false);
    }
    if lapic.x2apic {
        for msr in 0x800..0x900 {
            msr_bitmap_clear(cpu.msr_bitmap, msr, false);
            msr_bitmap_clear(cpu.msr_bitmap, msr, true);
        }
    }
    let mut args = guest::MsrArgs {
        x2apic: lapic.x2apic.into(),
        out: [0; 7],
    };
    let mut vm = Vm::new(&raw mut args as u64);
    let mut seen = [(0u32, false); 8];
    let mut nseen = 0;
    let outcome = loop {
        let e = match vm.run() {
            Ok(e) => e,
            Err(err) => break Err(Event::Error(err)),
        };
        match e.basic() {
            reason::RDMSR | reason::WRMSR => {
                let msr = vm.regs.rcx as u32;
                let write = e.basic() == reason::WRMSR;
                if nseen < seen.len() {
                    seen[nseen] = (msr, write);
                    nseen += 1;
                }
                if !write {
                    let v = match msr {
                        0x1b => FAKE_APIC_BASE,
                        0xc000_0103 => FAKE_TSC_AUX,
                        _ => FAKE_HV_MSR,
                    };
                    vm.regs.rax = v & 0xffff_ffff;
                    vm.regs.rdx = v >> 32;
                }
                vm.skip(&e);
            }
            reason::VMCALL if vm.regs.rax == HC_DONE => break Ok(()),
            _ => break Err(Event::Exit(e)),
        }
    };
    // SAFETY: EFER and PAT exist on every x86-64 CPU.
    let (efer, pat) = unsafe { (x86::rdmsr(x86::MSR_EFER), x86::rdmsr(x86::MSR_PAT)) };
    let o = args.out;
    let expected = [
        (0x1b, false),
        (0xc000_0103, false),
        (0x277, true),
        (0x4000_0000, false),
    ];
    let exits_ok = nseen == expected.len() && seen[..nseen] == expected;
    let values_ok = o[1] == FAKE_APIC_BASE
        && o[3] == FAKE_TSC_AUX
        && o[6] == FAKE_HV_MSR
        && o[2] == efer
        && o[4] == pat
        && o[0] != 0;
    match outcome {
        Ok(()) => report::check(
            i,
            Item::MsrBitmap,
            exits_ok && values_ok,
            format_args!(
                "exits={:x?} tsc={:#x} efer={:#x} pat={:#x} (expected exits on 0x1b R, 0xc0000103 R, 0x277 W, 0x40000000 R)",
                &seen[..nseen],
                o[0],
                o[2],
                o[4]
            ),
        ),
        Err(ev) => report::fail(
            i,
            Item::MsrBitmap,
            format_args!("{ev}; exits={:x?}", &seen[..nseen]),
        ),
    }
    if lapic.x2apic && outcome.is_ok() {
        report::check(
            i,
            Item::LapicX2apicL2,
            o[5] == u64::from(lapic.id()),
            format_args!("L2 RDMSR 0x802 = {:#x}, L1 APIC ID {:#x}", o[5], lapic.id()),
        );
    }
}

pub fn io_bitmap(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    try_load!(
        i,
        Item::IoBitmap,
        load(c, cpu, cpu.vmcs, &Cfg::new(c), &long(guest::io))
    );
    for port in 0x3f8..=0x3ff {
        io_bitmap_set(cpu, port, false);
    }
    let mut vm = Vm::new(0);
    let mut seen = [(0u16, false); 6];
    let mut nseen = 0;
    let mut report_vals = (0, 0);
    let outcome = loop {
        let e = match vm.run() {
            Ok(e) => e,
            Err(err) => break Err(Event::Error(err)),
        };
        match e.basic() {
            reason::IO => {
                let port = (e.qual >> 16) as u16;
                let is_in = e.qual & 8 != 0;
                if nseen < seen.len() {
                    seen[nseen] = (port, is_in);
                    nseen += 1;
                }
                if is_in {
                    vm.regs.rax = (vm.regs.rax & !0xff) | 0x5a;
                }
                vm.skip(&e);
            }
            reason::VMCALL if vm.regs.rax == HC_REPORT => {
                report_vals = (vm.regs.rdi, vm.regs.rsi);
                for port in 0x3f8..=0x3ff {
                    io_bitmap_set(cpu, port, true);
                }
                vm.skip(&e);
            }
            reason::VMCALL if vm.regs.rax == HC_DONE => break Ok(()),
            _ => break Err(Event::Exit(e)),
        }
    };
    let expected = [(0x80, false), (0xc000, true), (0x3f8, false)];
    match outcome {
        Ok(()) => report::check(
            i,
            Item::IoBitmap,
            seen[..nseen] == expected && report_vals.1 == 0x5a && report_vals.0 & 0x20 != 0,
            format_args!(
                "exits={:x?} (expected 0x80 out, 0xc000 in, 0x3f8 out after hiding COM1); L2 COM1 LSR={:#x}",
                &seen[..nseen],
                report_vals.0
            ),
        ),
        Err(ev) => report::fail(
            i,
            Item::IoBitmap,
            format_args!("{ev}; exits={:x?}", &seen[..nseen]),
        ),
    }
}

pub fn preempt(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    if !vmx::allowed(c.caps.pin, pin::PREEMPT_TIMER) {
        report::skip(
            i,
            Item::PreemptTimer,
            format_args!("preemption timer not supported"),
        );
        return report::skip(
            i,
            Item::PreemptHlt,
            format_args!("preemption timer not supported"),
        );
    }
    let rate = c.caps.preempt_rate();
    let ticks = ms(c, 5) >> rate;
    let lapic = Lapic::current();
    for halt in [false, true] {
        let item = if halt {
            Item::PreemptHlt
        } else {
            Item::PreemptTimer
        };
        let mut cfg = Cfg::new(c);
        cfg.pin |= pin::PREEMPT_TIMER;
        if halt {
            cfg.proc &= !proc::HLT;
        }
        try_load!(i, item, load(c, cpu, cpu.vmcs, &cfg, &long(guest::spin)));
        w(f::PREEMPT_TIMER, ticks);
        let spin = guest::Spin {
            cycles: ms(c, 2000),
            flag: core::ptr::null(),
            flag_value: 0,
            halt: halt.into(),
        };
        if halt {
            arm_lapic_timer(&lapic, 200_000_000);
        }
        let mut vm = Vm::new(&raw const spin as u64);
        let mut n = Counts::default();
        let t0 = x86::rdtsc();
        let ev = step(&mut vm, &mut n);
        let dt = x86::rdtsc() - t0;
        if halt {
            disarm_lapic_timer(&lapic);
        }
        match ev {
            Event::Exit(x) if x.basic() == reason::PREEMPT_TIMER => report::pass(
                i,
                item,
                format_args!(
                    "exit after {} us (programmed 5000 us, rate 2^{rate}); activity at exit={}",
                    us(c, dt),
                    x.activity
                ),
            ),
            ev => report::fail(i, item, format_args!("{ev} after {} us", us(c, dt))),
        }
    }
}

fn arm_lapic_timer(lapic: &Lapic, count: u32) {
    lapic.write(x86::APIC_TIMER_DIV, 0xb);
    lapic.write(x86::APIC_LVT_TIMER, x86::VEC_TIMER.into());
    lapic.write(x86::APIC_TIMER_INIT, count);
}

fn disarm_lapic_timer(lapic: &Lapic) {
    lapic.write(x86::APIC_LVT_TIMER, 1 << 16 | u32::from(x86::VEC_TIMER));
    lapic.write(x86::APIC_TIMER_INIT, 0);
    if lapic.isr_bit(x86::VEC_TIMER) {
        lapic.eoi();
    }
}

/// LAPIC-timer interrupt while L2 runs: with acknowledge-on-exit (vector in the exit
/// information) and without it (the interrupt stays pending and the host IDT takes it).
pub fn extint(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    let lapic = Lapic::current();
    let saved = [
        lapic.read(x86::APIC_LVT_TIMER),
        lapic.read(x86::APIC_TIMER_DIV),
        lapic.read(x86::APIC_TIMER_INIT),
        lapic.read(x86::APIC_TPR),
    ];
    lapic.write(x86::APIC_TPR, 0);
    for ack in [true, false] {
        let item = if ack {
            Item::ExtIntAck
        } else {
            Item::ExtIntPending
        };
        let mut cfg = Cfg::new(c);
        if ack {
            cfg.exit |= exit::ACK_INTR;
        }
        let a = try_load!(i, item, load(c, cpu, cpu.vmcs, &cfg, &long(guest::spin)));
        let spin = guest::Spin {
            cycles: ms(c, 2000),
            flag: core::ptr::null(),
            flag_value: 0,
            halt: 0,
        };
        let mut vm = Vm::new(&raw const spin as u64);
        let mut n = Counts::default();
        let hits0 = x86::TIMER_HITS.load(core::sync::atomic::Ordering::SeqCst);
        arm_lapic_timer(&lapic, 100_000);
        let ev = step(&mut vm, &mut n);
        match ev {
            Event::Exit(x) if x.basic() == reason::EXTERNAL_INTERRUPT => {
                let valid = x.intr_info >> 31 != 0;
                let vector = (x.intr_info & 0xff) as u8;
                if ack {
                    let isr = lapic.isr_bit(x86::VEC_TIMER);
                    lapic.eoi();
                    report::check(
                        i,
                        item,
                        valid && vector == x86::VEC_TIMER && isr && a.exit & exit::ACK_INTR != 0,
                        format_args!(
                            "intr_info={:#x} (vector {vector:#x}), ISR bit set={isr}",
                            x.intr_info
                        ),
                    );
                } else {
                    let irr = lapic.irr_bit(x86::VEC_TIMER);
                    // SAFETY: the probe IDT handles VEC_TIMER.
                    unsafe { x86::interrupt_window() };
                    let hits = x86::TIMER_HITS.load(core::sync::atomic::Ordering::SeqCst) - hits0;
                    report::check(
                        i,
                        item,
                        !valid && irr && hits == 1,
                        format_args!(
                            "intr_info={:#x}, IRR bit pending={irr}, host IDT deliveries={hits}",
                            x.intr_info
                        ),
                    );
                }
            }
            ev => report::fail(i, item, format_args!("{ev}")),
        }
        disarm_lapic_timer(&lapic);
    }
    lapic.write(x86::APIC_TIMER_DIV, saved[1]);
    lapic.write(x86::APIC_LVT_TIMER, saved[0]);
    lapic.write(x86::APIC_TIMER_INIT, saved[2]);
    lapic.write(x86::APIC_TPR, saved[3]);
}

/// L2 uses the passed-through LAPIC directly: reads its ID, sends itself a fixed IPI (expects an
/// external-interrupt exit), then sends itself an NMI (expects an NMI exit).
pub fn lapic_l2(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    let lapic = Lapic::current();
    let item = if lapic.x2apic {
        Item::LapicX2apicL2
    } else {
        Item::LapicXapicL2
    };
    let mut args = guest::Lapic {
        x2apic: lapic.x2apic.into(),
        base: lapic.base,
        dest: lapic.id().into(),
        icr: 0,
        cycles: ms(c, 1000),
    };
    let open_x2apic = |cpu: &PerCpu| {
        if lapic.x2apic {
            for msr in 0x800..0x900 {
                msr_bitmap_clear(cpu.msr_bitmap, msr, false);
                msr_bitmap_clear(cpu.msr_bitmap, msr, true);
            }
        }
    };
    try_load!(
        i,
        item,
        load(c, cpu, cpu.vmcs, &Cfg::new(c), &long(guest::lapic_read))
    );
    open_x2apic(cpu);
    let mut vm = Vm::new(&raw const args as u64);
    let mut n = Counts::default();
    match step(&mut vm, &mut n) {
        Event::Call(HC_DONE, id, ver) => {
            let l2_id = if lapic.x2apic { id } else { id >> 24 };
            report::check(
                i,
                item,
                l2_id == lapic.id().into() && ver == lapic.read(x86::APIC_VERSION).into(),
                format_args!(
                    "L2 read ID={id:#x} version={ver:#x}; L1 APIC ID {:#x}",
                    lapic.id()
                ),
            );
        }
        ev => report::fail(i, item, format_args!("{ev}")),
    }

    let mut cfg = Cfg::new(c);
    cfg.exit |= exit::ACK_INTR;
    args.icr = u64::from(x86::VEC_SELF_IPI) | u64::from(x86::ICR_ASSERT);
    try_load!(
        i,
        Item::SelfIpiL2,
        load(c, cpu, cpu.vmcs, &cfg, &long(guest::self_ipi))
    );
    open_x2apic(cpu);
    let mut vm = Vm::new(&raw const args as u64);
    match step(&mut vm, &mut n) {
        Event::Exit(x) if x.basic() == reason::EXTERNAL_INTERRUPT => {
            let vector = (x.intr_info & 0xff) as u8;
            lapic.eoi();
            report::check(
                i,
                Item::SelfIpiL2,
                x.intr_info >> 31 != 0 && vector == x86::VEC_SELF_IPI,
                format_args!("L2 self-IPI via LAPIC: intr_info={:#x}", x.intr_info),
            );
        }
        ev => report::fail(i, Item::SelfIpiL2, format_args!("{ev}")),
    }

    args.icr = u64::from(x86::ICR_NMI | x86::ICR_ASSERT);
    try_load!(
        i,
        Item::SelfNmi,
        load(c, cpu, cpu.vmcs, &Cfg::new(c), &long(guest::self_ipi))
    );
    open_x2apic(cpu);
    let mut vm = Vm::new(&raw const args as u64);
    match step(&mut vm, &mut n) {
        Event::Exit(x) if x.basic() == reason::EXCEPTION_NMI => {
            x86::unblock_nmi();
            report::check(
                i,
                Item::SelfNmi,
                x.intr_info >> 31 != 0 && (x.intr_info >> 8) & 7 == 2 && x.intr_info & 0xff == 2,
                format_args!("L2 self-NMI via LAPIC: intr_info={:#x}", x.intr_info),
            );
        }
        ev => report::fail(i, Item::SelfNmi, format_args!("{ev}")),
    }
}

/// Interrupt-window exit, then injection of an external interrupt and an NMI into L2.
pub fn inject(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    let mut cfg = Cfg::new(c);
    cfg.proc |= proc::INTR_WINDOW;
    let a = try_load!(
        i,
        Item::IntrWindow,
        load(c, cpu, cpu.vmcs, &cfg, &long(guest::inject))
    );
    if a.proc & proc::INTR_WINDOW == 0 {
        return report::skip(
            i,
            Item::IntrWindow,
            format_args!("interrupt-window exiting unavailable"),
        );
    }
    let mut vm = Vm::new(ms(c, 500));
    let mut n = Counts::default();
    match step(&mut vm, &mut n) {
        Event::Exit(x) if x.basic() == reason::INTR_WINDOW => {
            report::pass(
                i,
                Item::IntrWindow,
                format_args!("exit after STI at rip={:#x}", x.rip),
            );
            w(f::PROC, u64::from(a.proc & !proc::INTR_WINDOW));
            w(f::ENTRY_INTR_INFO, 1 << 31 | u64::from(x86::VEC_INJECT));
        }
        ev => return report::fail(i, Item::IntrWindow, format_args!("{ev}")),
    }
    match step(&mut vm, &mut n) {
        Event::Call(HC_REPORT, 1, 1) => w(f::ENTRY_INTR_INFO, 1 << 31 | 2 << 8 | 2),
        ev => {
            return report::fail(
                i,
                Item::Injection,
                format_args!("external interrupt not delivered: {ev}"),
            );
        }
    }
    match step(&mut vm, &mut n) {
        Event::Call(HC_DONE, 1, 1) => report::pass(
            i,
            Item::Injection,
            format_args!(
                "injected vector {:#x} and an NMI reached the L2 IDT",
                x86::VEC_INJECT
            ),
        ),
        ev => report::fail(i, Item::Injection, format_args!("NMI not delivered: {ev}")),
    }
}

pub fn triple_fault(c: &Ctx, cpu: &PerCpu) {
    let i = cpu.index;
    let mut cfg = Cfg::new(c);
    cfg.exc_bitmap = 0;
    try_load!(
        i,
        Item::TripleFault,
        load(c, cpu, cpu.vmcs, &cfg, &long(guest::triple))
    );
    w(f::GUEST_IDTR_LIMIT, 0);
    let mut vm = Vm::new(0);
    let mut n = Counts::default();
    match step(&mut vm, &mut n) {
        Event::Exit(x) if x.basic() == reason::TRIPLE_FAULT => report::pass(
            i,
            Item::TripleFault,
            format_args!("L1 got exit 2 at rip={:#x}", x.rip),
        ),
        ev => report::fail(i, Item::TripleFault, format_args!("{ev}")),
    }
}
