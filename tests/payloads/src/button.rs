// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! OpenVMM's ACPI power button, a level-triggered interrupt that a child's VMM raises on demand
//! (`vm/devices/chipset/src/acpi_power_button.rs` in OpenVMM). The payload asks for a press on its
//! console, as for every other command of OpenVMM's console, and the scenario's driver types it
//! (tests/scenarios/child-events/driver.sh). The button then holds its line high until the payload
//! releases it.

use core::sync::atomic::{AtomicBool, Ordering};

use crate::console::println;
use crate::time;

/// The IOAPIC input that the button's line drives, active high.
pub const LINE: u32 = 10;
/// The button's status register, 32 bits wide. Bit 0 reads 1 while the button holds its line, and a
/// write of 1 releases it.
const STATUS: *mut u32 = 0xfed8_0000 as *mut u32;
/// How long the driver gets for a press, in microseconds: short enough that a wait in vain in each of
/// the vmm_level case's modes ends well before the driver's own deadline.
pub const PRESS_US: u64 = 30_000_000;

/// Whether [`nmi_first`] saw its press.
static SEEN: AtomicBool = AtomicBool::new(false);

/// Asks for a press.
pub fn ask_press() {
    println!("payloads: console: shutdown --acpi");
}

/// Whether the button holds its line.
fn held() -> bool {
    // SAFETY: the boot page tables map the register, whose reads have no side effects.
    unsafe { STATUS.read_volatile() & 1 != 0 }
}

/// Releases the button.
pub fn release() {
    // SAFETY: the write only lowers the button's line.
    unsafe { STATUS.write_volatile(1) };
}

/// Asks for an NMI, and returns once OpenVMM has sent it: OpenVMM's console runs its commands in
/// order, so it presses the button, which the payload asks for next, only then.
pub fn nmi_first() {
    println!("payloads: console: nmi");
    ask_press();
    let seen = time::wait_for(PRESS_US, held);
    // OpenVMM logs the press right after it, on the console that the payload prints to next.
    let _ = time::delay(100_000);
    release();
    SEEN.store(seen, Ordering::SeqCst);
}

/// Whether [`nmi_first`] ran, and OpenVMM sent its NMI.
pub fn nmi_sent() -> bool {
    SEEN.load(Ordering::SeqCst)
}
