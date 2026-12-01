//! Multi-CPU checks, driven through EFI MP Services before ExitBootServices.

use core::ffi::c_void;
use core::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use core::time::Duration;

use uefi::Event;
use uefi::boot::{self, EventType, Tpl};
use uefi::proto::pi::mp::MpServices;

use crate::guest::{self, HC_DONE, HC_REPORT, HC_TIMEOUT};
use crate::mem::{self, Global};
use crate::probes::{
    self, Cfg, Counts, Event as Ev, Mode, PerCpu, ctx, long, step, vmx_disable, vmx_enable,
};
use crate::report::{self, Item, MAX_CPUS};
use crate::vmx::{self, Regs, Vm, f, reason, seg};
use crate::x86::{self, Lapic};
use crate::{dump, log};

const IDLE: u32 = 0;
const BASIC: u32 = 1;
const NMI_TARGET: u32 = 2;
const NMI_SENDER: u32 = 3;
const INIT_TARGET: u32 = 4;
const INIT_SENDER: u32 = 5;
const MIGRATE: u32 = 6;
const BARRIER: u32 = 7;
const X2APIC: u32 = 8;
const SIPI_TARGET: u32 = 9;
const SIPI_SENDER: u32 = 10;

const STAGE_IN_GUEST: u32 = 1;
const STAGE_WAIT_SIPI: u32 = 2;
const STAGE_SIPI_SEEN: u32 = 3;
const STAGE_DONE: u32 = 4;
const STAGE_ABORT: u32 = 5;
const STAGE_AFTER_VMXOFF: u32 = 6;

const MIGRATE_SEED: u64 = 0x1234_5678;
const MIGRATE_R1: u64 = 0x9999;
const BARRIER_ITERS: u64 = 100_000;

static TASKS: [AtomicU32; MAX_CPUS] = [const { AtomicU32::new(IDLE) }; MAX_CPUS];
static STAGE: AtomicU32 = AtomicU32::new(0);
static TARGET: AtomicU32 = AtomicU32::new(0);
static MIGRATE_VMCS: AtomicU64 = AtomicU64::new(0);
static MIGRATE_REGS: Global<Regs> = Global::new(Regs {
    rax: 0,
    rbx: 0,
    rcx: 0,
    rdx: 0,
    rsi: 0,
    rdi: 0,
    rbp: 0,
    unused_rsp: 0,
    r8: 0,
    r9: 0,
    r10: 0,
    r11: 0,
    r12: 0,
    r13: 0,
    r14: 0,
    r15: 0,
});
static BARRIER_STATE: Global<guest::Barrier> = Global::new(guest::Barrier {
    expected: 0,
    arrived: AtomicU32::new(0),
    left: AtomicU32::new(0),
    counter: AtomicU64::new(0),
    iters: BARRIER_ITERS,
    cycles: 0,
});

extern "efiapi" fn ap_entry(_: *mut c_void) {
    // SAFETY: APs run the probe with interrupts masked; nothing on them expects interrupts.
    unsafe { x86::cli() };
    let cpu = probes::enter_cpu();
    match TASKS[cpu.index].load(Ordering::SeqCst) {
        BASIC => ap_basic(cpu),
        NMI_TARGET => nmi_target(cpu),
        NMI_SENDER => nmi_sender(cpu),
        INIT_TARGET => init_target(cpu),
        INIT_SENDER => init_sender(cpu),
        MIGRATE => migrate_target(cpu),
        BARRIER => barrier_cpu(cpu),
        X2APIC => x2apic(cpu),
        SIPI_TARGET => sipi_target(cpu),
        SIPI_SENDER => sipi_sender(cpu),
        _ => {}
    }
}

fn run_on(mp: &MpServices, cpu: usize, task: u32) {
    TASKS[cpu].store(task, Ordering::SeqCst);
    let r = mp.startup_this_ap(
        cpu,
        ap_entry,
        core::ptr::null_mut(),
        None,
        Some(Duration::from_secs(30)),
    );
    TASKS[cpu].store(IDLE, Ordering::SeqCst);
    if let Err(e) = r {
        log!(
            "StartupThisAP(cpu{cpu}, task {task}) failed: {:?}",
            e.status()
        );
    }
}

fn run_pair(mp: &MpServices, pairs: &[(usize, u32)]) {
    for &(cpu, task) in pairs {
        TASKS[cpu].store(task, Ordering::SeqCst);
    }
    STAGE.store(0, Ordering::SeqCst);
    let r = mp.startup_all_aps(
        false,
        ap_entry,
        core::ptr::null_mut(),
        None,
        Some(Duration::from_secs(30)),
    );
    for &(cpu, _) in pairs {
        TASKS[cpu].store(IDLE, Ordering::SeqCst);
    }
    if let Err(e) = r {
        log!("StartupAllAPs failed: {:?}", e.status());
    }
}

fn wait_stage(want: u32, ms: u64) -> bool {
    let end = x86::rdtsc() + probes::ms(ctx(), ms);
    while x86::rdtsc() < end {
        match STAGE.load(Ordering::SeqCst) {
            s if s == want => return true,
            STAGE_ABORT => return false,
            _ => core::hint::spin_loop(),
        }
    }
    false
}

fn delay_ms(ms: u64) {
    let end = x86::rdtsc() + probes::ms(ctx(), ms);
    while x86::rdtsc() < end {
        core::hint::spin_loop();
    }
}

fn enable_or_abort(cpu: &PerCpu) -> bool {
    match vmx_enable(ctx(), cpu) {
        Ok(_) => true,
        Err(e) => {
            report::fail(cpu.index, Item::Vmxon, format_args!("VMXON failed: {e}"));
            STAGE.store(STAGE_ABORT, Ordering::SeqCst);
            false
        }
    }
}

fn ap_basic(cpu: &mut PerCpu) {
    let c = ctx();
    let i = cpu.index;
    dump::vmx_msrs(i);
    match vmx_enable(c, cpu) {
        Ok(fc) => report::pass(i, Item::Vmxon, format_args!("IA32_FEATURE_CONTROL={fc:#x}")),
        Err(e) => return report::fail(i, Item::Vmxon, format_args!("{e}")),
    }
    probes::entry64(c, cpu);
    probes::real_mode(c, cpu);
    probes::preempt(c, cpu);
    probes::extint(c, cpu);
    vmx_disable();
}

fn spin_target(cpu: &PerCpu, cycles_ms: u64) -> Option<(Vm, guest::Spin)> {
    let c = ctx();
    let spin = guest::Spin {
        cycles: probes::ms(c, cycles_ms),
        flag: &raw const STAGE,
        flag_value: STAGE_IN_GUEST,
        halt: 0,
    };
    match probes::load(c, cpu, cpu.vmcs, &Cfg::new(c), &long(guest::spin)) {
        Ok(_) => Some((Vm::new(0), spin)),
        Err(e) => {
            log!("cpu{} VMCS setup failed: {e}", cpu.index);
            None
        }
    }
}

fn nmi_target(cpu: &mut PerCpu) {
    let i = cpu.index;
    if !enable_or_abort(cpu) {
        return;
    }
    if let Some((mut vm, spin)) = spin_target(cpu, 3000) {
        vm.regs.rdi = &raw const spin as u64;
        let mut n = Counts::default();
        match step(&mut vm, &mut n) {
            Ev::Exit(x) if x.basic() == reason::EXCEPTION_NMI && (x.intr_info >> 8) & 7 == 2 => {
                x86::unblock_nmi();
                report::pass(
                    i,
                    Item::CrossNmi,
                    format_args!("NMI IPI from another CPU: intr_info={:#x}", x.intr_info),
                );
            }
            ev => report::fail(i, Item::CrossNmi, format_args!("{ev}")),
        }
    }
    STAGE.store(STAGE_DONE, Ordering::SeqCst);
    vmx_disable();
}

/// Sends `icr` to the target once its guest reports that it runs in L2.
fn send_when_in_guest(cpu: &PerCpu, icr: u32) -> bool {
    let dest = ctx().apic_ids[TARGET.load(Ordering::SeqCst) as usize];
    if !wait_stage(STAGE_IN_GUEST, 3000) {
        log!("cpu{}: target never entered L2", cpu.index);
        return false;
    }
    delay_ms(2);
    Lapic::current().send_ipi(dest, icr);
    log!("cpu{}: sent ICR {icr:#x} to APIC ID {dest:#x}", cpu.index);
    true
}

fn nmi_sender(cpu: &mut PerCpu) {
    if send_when_in_guest(cpu, x86::ICR_NMI | x86::ICR_ASSERT) {
        wait_stage(STAGE_DONE, 5000);
    }
}

static INIT_EXIT_SEEN: AtomicU32 = AtomicU32::new(0);

/// INIT IPI while the target runs L2 (docs/PLAN.md section 4.2 expects an INIT VM exit).
fn init_target(cpu: &mut PerCpu) {
    let i = cpu.index;
    INIT_EXIT_SEEN.store(0, Ordering::SeqCst);
    if !enable_or_abort(cpu) {
        return;
    }
    let Some((mut vm, spin)) = spin_target(cpu, 3000) else {
        STAGE.store(STAGE_ABORT, Ordering::SeqCst);
        return vmx_disable();
    };
    vm.regs.rdi = &raw const spin as u64;
    let mut n = Counts::default();
    match step(&mut vm, &mut n) {
        Ev::Exit(x) if x.basic() == reason::INIT => {
            INIT_EXIT_SEEN.store(1, Ordering::SeqCst);
            report::pass(
                i,
                Item::InitExit,
                format_args!("INIT IPI from another CPU caused exit 3"),
            );
        }
        ev => log!("cpu{i}: no INIT exit while in L2: {ev}"),
    }
    let _ = vmx::vmclear(cpu.vmcs);
    vmx_disable();
    STAGE.store(STAGE_AFTER_VMXOFF, Ordering::SeqCst);
    delay_ms(300);
    STAGE.store(STAGE_DONE, Ordering::SeqCst);
}

/// Sends INIT, then tells apart "INIT dropped" from "INIT held until VMXOFF" when no exit came.
fn init_sender(cpu: &mut PerCpu) {
    let target = TARGET.load(Ordering::SeqCst) as usize;
    if !send_when_in_guest(cpu, x86::ICR_INIT | x86::ICR_ASSERT) {
        return;
    }
    let end = x86::rdtsc() + probes::ms(ctx(), 6000);
    while x86::rdtsc() < end && STAGE.load(Ordering::SeqCst) == STAGE_IN_GUEST {
        core::hint::spin_loop();
    }
    let left_l2 = STAGE.load(Ordering::SeqCst) != STAGE_IN_GUEST;
    let survived = wait_stage(STAGE_DONE, 2000);
    if INIT_EXIT_SEEN.load(Ordering::SeqCst) == 0 {
        report::fail(
            target,
            Item::InitExit,
            format_args!(
                "no VM exit for INIT while in L2; {}",
                match (left_l2, survived) {
                    (true, true) => "the CPU kept running after VMXOFF, so the INIT was dropped",
                    (true, false) => "the INIT stayed pending and reset the CPU after VMXOFF",
                    _ => "the target never left L2",
                }
            ),
        );
    }
}

/// VM entry straight into the wait-for-SIPI activity state, a SIPI from another CPU, and a
/// real-mode start at the SIPI vector: the root's AP start-up path (docs/PLAN.md section 4.2).
fn sipi_target(cpu: &mut PerCpu) {
    let c = ctx();
    let i = cpu.index;
    if !enable_or_abort(cpu) {
        return;
    }
    if let Err(e) = probes::load(c, cpu, cpu.vmcs, &Cfg::new(c), &Mode::Real { cs_base: 0 }) {
        report::fail(i, Item::WaitSipi, format_args!("VMCS setup failed: {e}"));
        STAGE.store(STAGE_ABORT, Ordering::SeqCst);
        return vmx_disable();
    }
    probes::w(f::GUEST_ACTIVITY, 3);
    let mut vm = Vm::new(0);
    let mut n = Counts::default();
    STAGE.store(STAGE_WAIT_SIPI, Ordering::SeqCst);
    let advertised = c.caps.wait_for_sipi();
    let vector = match step(&mut vm, &mut n) {
        Ev::Exit(x) if x.basic() == reason::SIPI => {
            report::pass(
                i,
                Item::WaitSipi,
                format_args!("entry with activity state 3 (advertised={advertised})"),
            );
            report::pass(
                i,
                Item::SipiExit,
                format_args!("SIPI exit, vector {:#x}", x.qual & 0xff),
            );
            STAGE.store(STAGE_SIPI_SEEN, Ordering::SeqCst);
            x.qual & 0xff
        }
        ev => {
            report::fail(
                i,
                Item::WaitSipi,
                format_args!("{ev} (IA32_VMX_MISC[8]={})", u8::from(advertised)),
            );
            STAGE.store(STAGE_ABORT, Ordering::SeqCst);
            return vmx_disable();
        }
    };
    probes::w(f::GUEST_SEL + 2 * seg::CS, vector << 8);
    probes::w(f::GUEST_BASE + 2 * seg::CS, vector << 12);
    probes::w(f::GUEST_RIP, 0);
    probes::w(f::GUEST_ACTIVITY, 0);
    match step(&mut vm, &mut n) {
        Ev::Call(rax, _, _) if rax as u32 == 0xdead_beef && vector << 12 == c.low_page => {
            report::pass(
                i,
                Item::SipiStart,
                format_args!("real-mode code at {:#x} ran after the SIPI", vector << 12),
            )
        }
        ev => report::fail(i, Item::SipiStart, format_args!("{ev}")),
    }
    STAGE.store(STAGE_DONE, Ordering::SeqCst);
    vmx_disable();
}

fn sipi_sender(cpu: &mut PerCpu) {
    let c = ctx();
    let dest = c.apic_ids[TARGET.load(Ordering::SeqCst) as usize];
    if !wait_stage(STAGE_WAIT_SIPI, 3000) {
        return log!("cpu{}: target never tried wait-for-SIPI", cpu.index);
    }
    let vector = (c.low_page >> 12) as u32;
    let lapic = Lapic::current();
    let mut sent = 0;
    while STAGE.load(Ordering::SeqCst) == STAGE_WAIT_SIPI && sent < 50 {
        delay_ms(20);
        lapic.send_ipi(dest, x86::ICR_SIPI | x86::ICR_ASSERT | vector);
        sent += 1;
    }
    log!(
        "cpu{}: sent {sent} SIPI(s) with vector {vector:#x}",
        cpu.index
    );
    wait_stage(STAGE_DONE, 5000);
}
/// Starts a guest on the BSP, VMCLEARs its VMCS at a VMCALL, and resumes it on `target`.
fn migration(mp: &MpServices, bsp: &PerCpu, target: usize) {
    let c = ctx();
    let i = bsp.index;
    let vmcs = mem::alloc(1);
    if vmx_enable(c, bsp).is_err() {
        return report::fail(i, Item::Migration, format_args!("VMXON failed on the BSP"));
    }
    let loaded = probes::load(c, bsp, vmcs, &Cfg::new(c), &long(guest::migrate));
    let mut vm = Vm::new(MIGRATE_SEED);
    let mut n = Counts::default();
    let first = match loaded {
        Ok(_) => step(&mut vm, &mut n),
        Err(e) => Ev::Error(e),
    };
    let ok = matches!(first, Ev::Call(HC_REPORT, MIGRATE_SEED, 1));
    let cleared = vmx::vmclear(vmcs);
    vmx_disable();
    if !ok || cleared.is_err() {
        return report::fail(
            i,
            Item::Migration,
            format_args!("phase 1 on cpu{i}: {first}; VMCLEAR {cleared:?}"),
        );
    }
    vm.regs.rax = MIGRATE_R1;
    // SAFETY: the AP reads the registers only after StartupThisAP hands it the task.
    unsafe { *MIGRATE_REGS.get() = vm.regs };
    MIGRATE_VMCS.store(vmcs, Ordering::SeqCst);
    log!(
        "VMCS {vmcs:#x} launched on cpu{i}, VMCLEARed at the first VMCALL; resuming on cpu{target}"
    );
    run_on(mp, target, MIGRATE);
}

fn migrate_target(cpu: &mut PerCpu) {
    let c = ctx();
    let i = cpu.index;
    let vmcs = MIGRATE_VMCS.load(Ordering::SeqCst);
    if vmx_enable(c, cpu).is_err() {
        return report::fail(i, Item::Migration, format_args!("VMXON failed"));
    }
    if let Err(e) = vmx::vmptrld(vmcs) {
        report::fail(i, Item::Migration, format_args!("VMPTRLD: {e}"));
        return vmx_disable();
    }
    probes::host_state(&c.caps, cpu);
    let mut vm = Vm {
        // SAFETY: written by the BSP before this task started.
        regs: unsafe { *MIGRATE_REGS.get() },
        launched: false,
    };
    let mut n = Counts::default();
    let want = MIGRATE_SEED.wrapping_mul(31).wrapping_add(MIGRATE_R1);
    match step(&mut vm, &mut n) {
        Ev::Call(HC_REPORT, acc, 2) if acc == want => report::pass(
            i,
            Item::Migration,
            format_args!("VMLAUNCH of the cleared VMCS continued the guest (acc={acc:#x})"),
        ),
        ev => report::fail(
            i,
            Item::Migration,
            format_args!("{ev}; expected acc={want:#x}"),
        ),
    }
    let _ = vmx::vmclear(vmcs);
    vmx_disable();
}

fn barrier_cpu(cpu: &mut PerCpu) {
    let c = ctx();
    let i = cpu.index;
    if vmx_enable(c, cpu).is_err() {
        return report::fail(i, Item::Concurrent, format_args!("VMXON failed"));
    }
    let b = BARRIER_STATE.get();
    if let Err(e) = probes::load(c, cpu, cpu.vmcs, &Cfg::new(c), &long(guest::barrier)) {
        report::fail(i, Item::Concurrent, format_args!("VMCS setup failed: {e}"));
        return vmx_disable();
    }
    let mut vm = Vm::new(b as u64);
    let mut n = Counts::default();
    let mut intrs = 0;
    let ev = loop {
        match step(&mut vm, &mut n) {
            Ev::Exit(x) if x.basic() == reason::EXTERNAL_INTERRUPT => {
                intrs += 1;
                // SAFETY: the probe IDT keeps the firmware's interrupt handlers.
                unsafe { x86::interrupt_window() };
            }
            ev => break ev,
        }
    };
    // SAFETY: the barrier lives for the whole run.
    let expected = unsafe { (*b).expected };
    match ev {
        Ev::Call(HC_DONE, counter, _) => report::check(
            i,
            Item::Concurrent,
            counter == u64::from(expected) * BARRIER_ITERS,
            format_args!(
                "{expected} vCPUs met inside L2; shared counter={counter}; host interrupts={intrs}"
            ),
        ),
        Ev::Call(HC_TIMEOUT, count, phase) => report::fail(
            i,
            Item::Concurrent,
            format_args!("barrier {phase} timed out with {count}/{expected}"),
        ),
        ev => report::fail(i, Item::Concurrent, format_args!("{ev}")),
    }
    vmx_disable();
}

/// All CPUs meet inside L2. The BSP takes part through a non-blocking StartupAllAPs; if the
/// firmware refuses that, the APs run the barrier alone.
fn concurrency(mp: &MpServices, bsp: &mut PerCpu) {
    let c = ctx();
    let n = c.ncpus;
    let b = BARRIER_STATE.get();
    // SAFETY: no CPU uses the barrier until the APs are started below.
    unsafe {
        (*b).expected = n as u32;
        (*b).cycles = probes::ms(c, 10_000);
    }
    for t in TASKS.iter().take(n).skip(1) {
        t.store(BARRIER, Ordering::SeqCst);
    }
    // SAFETY: a plain event with no notification function.
    let event = unsafe { boot::create_event(EventType::empty(), Tpl::CALLBACK, None, None) };
    let started = event.as_ref().ok().map(|ev| {
        // SAFETY: the clone is handed to MP Services, which signals it; we keep the original.
        let clone: Event = unsafe { ev.unsafe_clone() };
        mp.startup_all_aps(
            false,
            ap_entry,
            core::ptr::null_mut(),
            Some(clone),
            Some(Duration::from_secs(30)),
        )
    });
    match (started, event) {
        (Some(Ok(())), Ok(ev)) => {
            log!("non-blocking StartupAllAPs: the BSP joins the barrier");
            barrier_cpu(bsp);
            let _ = boot::wait_for_event(&[ev]);
        }
        (r, _) => {
            log!(
                "non-blocking StartupAllAPs unavailable ({:?}); APs only",
                r.map(|x| x.map_err(|e| e.status()))
            );
            // SAFETY: as above; no AP is running.
            unsafe {
                (*b).expected = (n - 1) as u32;
                (*b).arrived.store(0, Ordering::SeqCst);
            }
            let _ = mp.startup_all_aps(
                false,
                ap_entry,
                core::ptr::null_mut(),
                None,
                Some(Duration::from_secs(30)),
            );
        }
    }
    for t in TASKS.iter() {
        t.store(IDLE, Ordering::SeqCst);
    }
}

/// Switches this AP's LAPIC to x2APIC mode if needed, then repeats the MSR-bitmap and LAPIC
/// passthrough checks so the x2APIC MSR path from L2 is covered.
fn x2apic(cpu: &mut PerCpu) {
    let c = ctx();
    let i = cpu.index;
    let lapic = Lapic::current();
    if !lapic.x2apic {
        if x86::cpuid(1, 0)[2] & (1 << 21) == 0 {
            return report::skip(i, Item::LapicX2apicL2, format_args!("no x2APIC"));
        }
        // SAFETY: switching an AP's LAPIC from xAPIC to x2APIC mode is architecturally allowed.
        unsafe { x86::wrmsr(x86::MSR_APIC_BASE, x86::rdmsr(x86::MSR_APIC_BASE) | 1 << 10) };
        log!("cpu{i}: LAPIC switched to x2APIC mode");
    }
    if vmx_enable(c, cpu).is_err() {
        return report::fail(i, Item::LapicX2apicL2, format_args!("VMXON failed"));
    }
    probes::msr_bitmap(c, cpu);
    probes::lapic_l2(c, cpu);
    vmx_disable();
}

pub fn run(mp: &MpServices, bsp: &mut PerCpu) {
    let n = ctx().ncpus;
    for ap in 1..n {
        run_on(mp, ap, BASIC);
    }
    if n >= 3 {
        TARGET.store(1, Ordering::SeqCst);
        run_pair(mp, &[(1, NMI_TARGET), (2, NMI_SENDER)]);
    }
    if n >= 2 {
        migration(mp, bsp, 1);
    }
    concurrency(mp, bsp);
    if n >= 2 {
        run_on(mp, n - 1, X2APIC);
    }
    if n >= 3 {
        TARGET.store(1, Ordering::SeqCst);
        run_pair(mp, &[(1, SIPI_TARGET), (2, SIPI_SENDER)]);
        run_pair(mp, &[(1, INIT_TARGET), (2, INIT_SENDER)]);
    }
}
