//! hv, the hypervisor image that hvloader jumps to after ExitBootServices.

#![no_std]
#![no_main]

use core::panic::PanicInfo;

/// Entry point. A stub until `hv-early` brings up the real entry path.
#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    halt()
}

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    halt()
}

fn halt() -> ! {
    loop {
        // SAFETY: `hlt` only pauses the CPU until the next interrupt; it touches no memory.
        unsafe { core::arch::asm!("hlt", options(nomem, nostack)) };
    }
}
