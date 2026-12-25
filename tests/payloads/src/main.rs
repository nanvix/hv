// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bare-metal test payloads for hv's root partition, in the style of kvm-unit-tests (docs/PLAN.md
//! sections 4.3 and 8.2).
//!
//! The same image boots natively, through its PVH note (QEMU's `-kernel`), and as hv's root. Its
//! command line says where it runs, which sets what each test expects, and picks the console
//! (`cmdline`). The payload reports every check on the console, and ends the run through QEMU's
//! isa-debug-exit device (`exit`). OpenVMM boots it too, as the kernel of one of hv's children,
//! where it runs cases of its own and ends by powering off.

#![no_std]
#![no_main]

mod acpi;
mod apic;
mod boot;
mod button;
mod cases;
mod catch;
mod chain;
mod child;
mod cmdline;
mod console;
mod exit;
mod harness;
mod hypercall;
mod idt;
mod irq;
mod nmi;
mod smp;
mod time;
mod x86;

use core::cell::UnsafeCell;
use core::mem::MaybeUninit;
use core::panic::PanicInfo;

use crate::cmdline::Options;
use crate::console::println;
use crate::harness::Harness;

/// The boot information, which the APs share with the BSP.
struct Boot(UnsafeCell<MaybeUninit<boot::Info>>);

// SAFETY: `start` writes the boot information once, before any AP starts, and nothing writes it
// afterwards.
unsafe impl Sync for Boot {}

static BOOT: Boot = Boot(UnsafeCell::new(MaybeUninit::uninit()));

/// How long a child waits before it powers off, in microseconds, so that its last line gets out.
const LAST_LINE_US: u64 = 200_000;

/// The payload's Rust entry point, which the entry code calls on the boot stack with the boot
/// protocol and the address of its boot information.
extern "C" fn start(protocol: u32, info: usize) -> ! {
    idt::init();
    x86::choose_hypercall();
    let setup = boot::Info::parse(protocol, info)
        .and_then(|boot| Ok((Options::parse(boot.cmdline)?, boot)));
    console::init(
        setup
            .as_ref()
            .map_or(console::DEFAULT, |(options, _)| options.console),
    );
    let (options, boot) = setup
        .and_then(|setup| apic::init().map(|()| setup))
        .unwrap_or_else(|error| {
            println!("payloads: {error}");
            exit::exit(false)
        });
    // SAFETY: the BSP enters `start` once, and no AP runs yet.
    let boot: &'static boot::Info = unsafe { (*BOOT.0.get()).write(boot) };
    println!(
        "payloads: booted through {} at {:#x}, env {}",
        boot.protocol,
        boot::image_base(),
        options.env
    );
    if options.chain && boot.protocol == boot::Protocol::Pvh {
        println!("payloads: {}", chain::boot(boot));
        exit::exit(false)
    }
    let mut harness = Harness::new(options.env, boot, apic::id(), true);
    let own = options.child.or(options.smi.then_some(cases::SMI));
    let own = own.map(|cases| [cases]);
    let lists: &[_] = own.as_ref().map_or(&cases::BSP, |cases| cases);
    for cases in lists {
        harness.run(cases);
    }
    let passed = harness.summary().report();
    println!("payloads: {}", if passed { "passed" } else { "failed" });
    if options.child.is_some() {
        // OpenVMM copies the console from a socket to its output in a process that exits once the
        // child has powered off, and loses what it hasn't read by then (#3052). The UART can't say
        // when it has: its transmitter is empty as soon as the bytes are in the socket.
        let _ = time::delay(LAST_LINE_US);
        cases::power_off(boot);
    }
    exit::exit(passed)
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    println!("payloads: {info}");
    exit::exit(false)
}
