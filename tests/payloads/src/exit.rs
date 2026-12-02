// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The end of a run, through QEMU's isa-debug-exit device: QEMU exits with `(code << 1) | 1`. The
//! codes differ from hv's own (0x10 and 0x11), so hv ending a run can't pass for a payload result.

use crate::x86;

/// The isa-debug-exit port (`-device isa-debug-exit,iobase=0xf4,iosize=0x04`).
const PORT: u16 = 0xf4;
/// Every check passed.
const PASSED: u8 = 0x20;
/// A check failed, or the payload couldn't run its tests.
const FAILED: u8 = 0x21;

/// Ends the run, or halts where there's no isa-debug-exit device.
pub fn exit(passed: bool) -> ! {
    let code = if passed { PASSED } else { FAILED };
    // SAFETY: isa-debug-exit has no memory effects; elsewhere, nothing decodes the port.
    unsafe { x86::outb(PORT, code) };
    // QEMU ends the VM asynchronously.
    loop {
        x86::hlt();
    }
}
