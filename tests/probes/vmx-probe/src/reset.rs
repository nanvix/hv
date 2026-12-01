//! Reset behaviour (item 9): what QEMU/WHPX does when L2 triple-faults and L1 then resets the
//! platform (hv's root triple-fault policy), when L2 writes the reset register directly, and when
//! L1 itself triple-faults. A UEFI variable tells the second boot apart when QEMU reboots.

use uefi::proto::pi::mp::MpServices;
use uefi::runtime::{self, VariableAttributes, VariableVendor};
use uefi::{cstr16, guid};

use crate::guest;
use crate::log;
use crate::probes::{self, Cfg, Counts, PerCpu, ctx, long, step, vmx_disable, vmx_enable};
use crate::report::{self, Item};
use crate::x86::{self, outb};

const VENDOR: VariableVendor = VariableVendor(guid!("3c1d3b1e-6f8a-4d2c-9b5e-7a7f2f1d9e41"));

/// Returns the reset mode recorded by a previous boot, and clears it.
pub fn previous_boot() -> Option<u8> {
    let mut buf = [0u8; 8];
    let (data, _) = runtime::get_variable(cstr16!("VmxProbeReset"), &VENDOR, &mut buf).ok()?;
    let v = data.first().copied();
    let _ = runtime::delete_variable(cstr16!("VmxProbeReset"), &VENDOR);
    v
}

fn remember(mode: u8) {
    let r = runtime::set_variable(
        cstr16!("VmxProbeReset"),
        &VENDOR,
        VariableAttributes::NON_VOLATILE | VariableAttributes::BOOTSERVICE_ACCESS,
        &[mode],
    );
    log!("reset marker stored: {:?}", r.map_err(|e| e.status()));
}

pub fn report_second_boot(mode: u8, mp: Option<&MpServices>) {
    let cpus = mp.and_then(|m| m.get_number_of_processors().ok());
    log!(
        "REBOOT detected after reset mode {mode}: firmware ran again; MP Services sees {:?} CPUs",
        cpus.map(|c| (c.total, c.enabled))
    );
}

fn cf9_reset() {
    log!("L1: writing 0x06 to port 0xcf9 (hard reset)");
    // SAFETY: deliberately resets the platform.
    unsafe {
        outb(0xcf9, 0x02);
        outb(0xcf9, 0x06);
    }
}

pub fn run(mode: &str, bsp: &PerCpu) {
    let c = ctx();
    let i = bsp.index;
    match mode {
        "reset-l2-triple" => {
            remember(1);
            if vmx_enable(c, bsp).is_err() {
                return log!("VMXON failed");
            }
            probes::triple_fault(c, bsp);
            vmx_disable();
            cf9_reset();
        }
        "reset-l2-cf9" => {
            remember(2);
            if vmx_enable(c, bsp).is_err() {
                return log!("VMXON failed");
            }
            let Ok(_) = probes::load(c, bsp, bsp.vmcs, &Cfg::new(c), &long(guest::cf9_reset))
            else {
                return log!("VMCS setup failed");
            };
            probes::io_passthrough(bsp, 0xcf9);
            let mut vm = crate::vmx::Vm::new(0);
            let mut n = Counts::default();
            log!("L2: writing 0x06 to port 0xcf9 with the port passed through");
            let ev = step(&mut vm, &mut n);
            report::fail(
                i,
                Item::TripleFault,
                format_args!("L2 reset write returned to L1: {ev}"),
            );
            vmx_disable();
        }
        "reset-l1-triple" => {
            remember(3);
            log!("L1: loading a zero-limit IDT and executing INT3 (triple fault)");
            let null = x86::DescPtr { limit: 0, base: 0 };
            // SAFETY: deliberately triple-faults the L1 vCPU.
            unsafe {
                x86::cli();
                x86::lidt(&null);
                core::arch::asm!("int3");
            }
        }
        "reset-kbd" => {
            remember(4);
            log!("L1: writing 0xfe to port 0x64 (keyboard-controller reset)");
            // SAFETY: deliberately resets the platform.
            unsafe { outb(0x64, 0xfe) };
        }
        _ => return log!("unknown mode {mode}"),
    }
    let end = x86::rdtsc() + probes::ms(c, 3000);
    while x86::rdtsc() < end {
        core::hint::spin_loop();
    }
    log!("reset mode {mode}: still running 3 s after the reset request");
}
