// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An output-only driver for 16550-compatible UARTs.
//!
//! The driver keeps no state besides the UART's I/O port, so any path, including a panic, can
//! write to a UART that [`init`] set up.

use hv_intrinsics::port;
use vstd::prelude::*;

/// The registers, as offsets from the UART's base port. With LCR.DLAB set, offsets 0 and 1 hold
/// the divisor latch instead.
const THR: u16 = 0;
const IER: u16 = 1;
const FCR: u16 = 2;
const LCR: u16 = 3;
const MCR: u16 = 4;
const LSR: u16 = 5;

const LCR_DLAB: u8 = 1 << 7;
/// 8 data bits, no parity, 1 stop bit.
const LCR_8N1: u8 = 0x03;
/// Enable the FIFOs and clear them.
const FCR_ENABLE_CLEAR: u8 = 0x07;
/// DTR and RTS.
const MCR_DTR_RTS: u8 = 0x03;
/// The divisor for 115200 baud, from the 1.8432 MHz reference clock.
const DIVISOR_115200: u16 = 1;
const LSR_THR_EMPTY: u8 = 1 << 5;

/// How many times a write polls LSR before it sends the byte anyway: a stuck UART slows hv's log
/// down rather than stopping hv.
const POLLS: u32 = 100_000;

verus! {

/// Sets up the UART at I/O port `port` for output at 115200 baud, 8N1, without interrupts. Its
/// eight ports lie outside PCI's configuration ports (`port::touches_config`), which it writes.
///
/// # Safety
///
/// `port` must be the base of a 16550-compatible UART's eight registers, or of no device.
#[verifier::external_body]
pub unsafe fn init(port: u16)
    requires
        !port::touches_config(port, 8),
{
    let [divisor_low, divisor_high] = DIVISOR_115200.to_le_bytes();
    // SAFETY: the caller guarantees that these ports belong to a UART, which only sends serial
    // data in response.
    unsafe {
        // Clear DLAB first, whatever the firmware left in LCR, so that offset 1 is IER.
        port::write_u8(port + LCR, LCR_8N1);
        port::write_u8(port + IER, 0);
        port::write_u8(port + LCR, LCR_DLAB);
        port::write_u8(port + THR, divisor_low);
        port::write_u8(port + IER, divisor_high);
        port::write_u8(port + LCR, LCR_8N1);
        port::write_u8(port + FCR, FCR_ENABLE_CLEAR);
        port::write_u8(port + MCR, MCR_DTR_RTS);
    }
}

/// Writes `bytes` to the UART at `port`, which [`init`] set up, and sends each LF as CR LF. Its
/// eight ports lie outside PCI's configuration ports (`port::touches_config`), as for [`init`].
///
/// # Safety
///
/// `port` must be the base of a 16550-compatible UART's eight registers, or of no device.
#[verifier::external_body]
pub unsafe fn write(port: u16, bytes: &[u8])
    requires
        !port::touches_config(port, 8),
{
    for &byte in bytes {
        // SAFETY: the caller guarantees that `port` is a UART.
        unsafe {
            if byte == b'\n' {
                put(port, b'\r');
            }
            put(port, byte);
        }
    }
}

/// Sends `byte` once the transmitter has room, or after [`POLLS`] polls.
///
/// # Safety
///
/// `port` must be the base of a 16550-compatible UART's eight registers, or of no device.
#[verifier::external]
unsafe fn put(port: u16, byte: u8) {
    for _ in 0..POLLS {
        // SAFETY: the caller guarantees a UART at `port`, or no device; reading its LSR only
        // clears the LSR's error bits, which touches no memory.
        if unsafe { port::read_u8(port + LSR) } & LSR_THR_EMPTY != 0 {
            break;
        }
    }
    // SAFETY: writing THR only sends `byte`.
    unsafe { port::write_u8(port + THR, byte) };
}

} // verus!
