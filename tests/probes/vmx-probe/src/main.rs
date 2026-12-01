//! Throwaway nested-VMX probe (docs/PLAN.md sections 7.4 and 7.5). A UEFI application that checks,
//! under QEMU/WHPX, the VT-x and VT-d features hv relies on and logs raw values to COM1.
//!
//! Modes (from `\vmx-probe.cfg` on the boot volume): `all` (default), `bsp`, `iommu`, and the
//! reset modes in `reset.rs`. The probe ends with an `isa-debug-exit` write of 0x10.

#![no_std]
#![no_main]

extern crate alloc;

mod dump;
mod ept;
mod guest;
mod iommu;
mod mem;
mod probes;
mod report;
mod reset;
mod serial;
mod smp;
mod vmx;
mod x86;

use alloc::string::String;
use core::ffi::c_void;
use core::time::Duration;

use uefi::boot::{self, MemoryType, OpenProtocolAttributes, OpenProtocolParams};
use uefi::mem::memory_map::MemoryMap;
use uefi::prelude::*;
use uefi::proto::pi::mp::MpServices;
use uefi::proto::unsafe_protocol;

use crate::ept::Ept;
use crate::probes::{Ctx, PerCpu};
use crate::report::{Item, MAX_CPUS};

/// EFI_TIMER_ARCH_PROTOCOL (PI spec): stopping the firmware tick keeps the BSP's interrupt checks
/// deterministic.
#[repr(C)]
#[unsafe_protocol("26baccb3-6f42-11d4-bce7-0080c73c8881")]
struct TimerArch {
    _register_handler: unsafe extern "efiapi" fn(*mut TimerArch, *mut c_void) -> Status,
    set_timer_period: unsafe extern "efiapi" fn(*mut TimerArch, u64) -> Status,
    get_timer_period: unsafe extern "efiapi" fn(*mut TimerArch, *mut u64) -> Status,
    _generate_soft_interrupt: unsafe extern "efiapi" fn(*mut TimerArch) -> Status,
}

fn with_timer_stopped(f: impl FnOnce()) {
    let timer = boot::get_handle_for_protocol::<TimerArch>()
        .ok()
        .and_then(|handle| {
            // SAFETY: the timer protocol stays installed for the life of boot services.
            unsafe {
                boot::open_protocol::<TimerArch>(
                    OpenProtocolParams {
                        handle,
                        agent: boot::image_handle(),
                        controller: None,
                    },
                    OpenProtocolAttributes::GetProtocol,
                )
            }
            .ok()
        });
    let Some(mut timer) = timer else {
        log!("timer architectural protocol unavailable; the firmware tick keeps running");
        return f();
    };
    let p: *mut TimerArch = &mut *timer;
    let mut period = 0u64;
    // SAFETY: `p` is the live protocol interface.
    unsafe {
        let _ = ((*p).get_timer_period)(p, &mut period);
        let _ = ((*p).set_timer_period)(p, 0);
    }
    log!("firmware timer stopped (period {period} x 100 ns)");
    f();
    // SAFETY: as above.
    let _ = unsafe { ((*p).set_timer_period)(p, period) };
    log!("firmware timer restarted");
}

fn exit_qemu(code: u8) -> ! {
    log!("=== vmx-probe done: isa-debug-exit {code:#x} ===");
    loop {
        // SAFETY: isa-debug-exit at 0xf4 ends the QEMU process.
        unsafe { x86::outb(0xf4, code) };
        core::hint::spin_loop();
    }
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    log!("PANIC on APIC ID {:#x}: {info}", x86::apic_id());
    exit_qemu(0x11)
}

fn read_mode() -> String {
    let Ok(sfs) = boot::get_image_file_system(boot::image_handle()) else {
        return "all".into();
    };
    let mut fs = uefi::fs::FileSystem::new(sfs);
    match fs.read(uefi::fs::Path::new(cstr16!("\\vmx-probe.cfg"))) {
        Ok(bytes) => String::from_utf8_lossy(&bytes).trim().into(),
        Err(_) => "all".into(),
    }
}

fn tsc_khz() -> u64 {
    let t0 = x86::rdtsc();
    boot::stall(Duration::from_millis(100));
    (x86::rdtsc() - t0) / 100
}

/// Top of RAM below 4 GiB, rounded up to 2 MiB (EPT maps it WB and the rest UC).
fn ram_top() -> u64 {
    let Ok(map) = boot::memory_map(MemoryType::LOADER_DATA) else {
        return 0x8000_0000;
    };
    let ram = [
        MemoryType::CONVENTIONAL,
        MemoryType::LOADER_CODE,
        MemoryType::LOADER_DATA,
        MemoryType::BOOT_SERVICES_CODE,
        MemoryType::BOOT_SERVICES_DATA,
        MemoryType::RUNTIME_SERVICES_CODE,
        MemoryType::RUNTIME_SERVICES_DATA,
        MemoryType::ACPI_RECLAIM,
        MemoryType::ACPI_NON_VOLATILE,
    ];
    let top = map
        .entries()
        .filter(|d| ram.contains(&d.ty))
        .map(|d| d.phys_start + d.page_count * mem::PAGE)
        .filter(|&end| end <= 1 << 32)
        .max()
        .unwrap_or(0x8000_0000);
    (top + 0x1f_ffff) & !0x1f_ffff
}

fn bsp_suite(bsp: &mut PerCpu) {
    let c = probes::ctx();
    let i = bsp.index;
    with_timer_stopped(|| {
        let was_on = x86::interrupts_enabled();
        // SAFETY: the firmware tick is stopped; the BSP runs the checks with interrupts masked.
        unsafe { x86::cli() };
        match probes::vmx_enable(c, bsp) {
            Ok(fc) => report::pass(
                i,
                Item::Vmxon,
                format_args!(
                    "IA32_FEATURE_CONTROL={fc:#x} CR0={:#x} CR4={:#x}",
                    x86::cr0(),
                    x86::cr4()
                ),
            ),
            Err(e) => {
                report::fail(i, Item::Vmxon, format_args!("{e}"));
                if was_on {
                    // SAFETY: restores the firmware's interrupt state.
                    unsafe { x86::sti() };
                }
                return;
            }
        }
        probes::entry64(c, bsp);
        probes::real_mode(c, bsp);
        probes::ept(c, bsp);
        probes::vpid(c, bsp);
        probes::msr_bitmap(c, bsp);
        probes::io_bitmap(c, bsp);
        probes::preempt(c, bsp);
        probes::extint(c, bsp);
        probes::lapic_l2(c, bsp);
        probes::inject(c, bsp);
        probes::triple_fault(c, bsp);
        probes::vmx_disable();
        if was_on {
            // SAFETY: restores the firmware's interrupt state.
            unsafe { x86::sti() };
        }
    });
}

#[entry]
fn main() -> Status {
    log!("");
    log!("=== vmx-probe start ===");
    x86::build_idt();
    x86::load_idt();
    let _ = boot::set_watchdog_timer(0, 0x10000, None);
    mem::init(4096);
    let mode = read_mode();
    log!("mode={mode}");
    let mp = boot::get_handle_for_protocol::<MpServices>()
        .ok()
        .and_then(|h| boot::open_protocol_exclusive::<MpServices>(h).ok());
    if let Some(prev) = reset::previous_boot() {
        reset::report_second_boot(prev, mp.as_deref());
        exit_qemu(0x10);
    }
    let tsc_khz = tsc_khz();
    let mut apic_ids = [0u32; MAX_CPUS];
    let mut ncpus = 1;
    apic_ids[0] = x86::apic_id();
    if let Some(mp) = &mp
        && let Ok(count) = mp.get_number_of_processors()
    {
        ncpus = count.total.min(MAX_CPUS);
        for (i, id) in apic_ids.iter_mut().enumerate().take(ncpus) {
            if let Ok(info) = mp.get_processor_info(i) {
                *id = info.processor_id as u32;
                log!(
                    "CPU {i}: APIC ID {:#x} bsp={} enabled={} package={} core={} thread={}",
                    info.processor_id,
                    info.is_bsp(),
                    info.is_enabled(),
                    info.location.package,
                    info.location.core,
                    info.location.thread
                );
            }
        }
    }
    log!(
        "TSC {tsc_khz} kHz; {ncpus} CPUs; UEFI {:?}",
        uefi::system::uefi_revision()
    );
    dump::cpuid(0);
    dump::vmx_msrs(0);
    dump::other_msrs(0);
    let Some(caps) = vmx::Caps::read() else {
        report::fail(
            0,
            Item::Vmxon,
            format_args!("IA32_VMX_BASIC raises #GP: no VMX"),
        );
        report::summary(ncpus);
        exit_qemu(0x11);
    };
    dump::decode(&caps);
    dump::xsave_ebx(0);
    let low_page = mem::alloc_low();
    // SAFETY: the low page is probe-owned and large enough for the code.
    unsafe {
        core::ptr::copy_nonoverlapping(
            guest::REAL_MODE_CODE.as_ptr(),
            low_page as *mut u8,
            guest::REAL_MODE_CODE.len(),
        )
    };
    let ram_top = ram_top();
    log!("real-mode/SIPI page {low_page:#x}; RAM top {ram_top:#x}");
    probes::init(Ctx {
        caps,
        ept: Ept::identity(ram_top),
        tsc_khz,
        low_page,
        ram_top,
        ncpus,
        apic_ids,
    });
    let bsp = probes::enter_cpu();
    match mode.as_str() {
        "all" => {
            bsp_suite(bsp);
            match &mp {
                Some(mp) => smp::run(mp, bsp),
                None => log!("no MP Services: multi-CPU checks skipped"),
            }
            iommu::run(bsp.index);
        }
        "bsp" => bsp_suite(bsp),
        "iommu" => iommu::run(bsp.index),
        m if m.starts_with("reset-") => reset::run(m, bsp),
        m => log!("unknown mode {m}"),
    }
    report::summary(ncpus);
    exit_qemu(0x10)
}
