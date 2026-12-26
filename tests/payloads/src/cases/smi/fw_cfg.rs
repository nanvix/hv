// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! QEMU's firmware configuration device (its docs/specs/fw_cfg.rst), through which its Q35 takes
//! what the firmware wants of SMIs (`etc/smi/`, in its hw/isa/lpc_ich9.c and hw/acpi/ich9.c).

use core::arch::asm;
use core::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use crate::{boot, x86};

/// The device's ports: the item to read, its bytes, and the address of a DMA access, whose two
/// halves are big-endian, the high one first.
const SELECTOR: u16 = 0x510;
const DATA: u16 = 0x511;
const DMA: u16 = 0x514;
/// The item that lists the files: their number, then each one's size, item, and name.
const DIRECTORY: u16 = 0x19;
const NAME_SIZE: usize = 56;
/// A DMA access's control bits: it selects the item in bits 31:16, and writes it.
const SELECT: u32 = 1 << 3;
const WRITE: u32 = 1 << 4;
/// The feature that has each command raise an SMI on every CPU, rather than on the one that gave it.
const BROADCAST: u64 = 1 << 0;

/// A DMA access, big-endian: its control, which the device clears once it's done, and the length and
/// the physical address of its data.
#[repr(C)]
struct Access {
    control: AtomicU32,
    length: AtomicU32,
    address: AtomicU64,
}

static ACCESS: Access = Access {
    control: AtomicU32::new(0),
    length: AtomicU32::new(0),
    address: AtomicU64::new(0),
};
static FEATURES: AtomicU64 = AtomicU64::new(0);

/// Has every SMI command reach every CPU, as on a real chipset, and returns whether QEMU agreed.
pub fn broadcast_smis() -> bool {
    let (Some(wanted), Some(agreed)) = (
        item(b"etc/smi/requested-features"),
        item(b"etc/smi/features-ok"),
    ) else {
        return false;
    };
    write(wanted, BROADCAST) && {
        select(agreed);
        read() == [1]
    }
}

/// The item that holds the file `name`.
fn item(name: &[u8]) -> Option<u16> {
    select(DIRECTORY);
    let count = u32::from_be_bytes(read());
    (0..count).find_map(|_| {
        let (_size, item, _reserved) = (read::<4>(), read::<2>(), read::<2>());
        let file: [u8; NAME_SIZE] = read();
        let found = file.starts_with(name) && file[name.len()] == 0;
        found.then_some(u16::from_be_bytes(item))
    })
}

fn select(item: u16) {
    // SAFETY: the write only chooses what the data port reads.
    unsafe { x86::outw(SELECTOR, item) };
}

/// The next `N` bytes of the item that [`select`] chose.
fn read<const N: usize>() -> [u8; N] {
    // SAFETY: the read only moves on in the item.
    [(); N].map(|()| unsafe { x86::inb(DATA) })
}

/// Writes `value` to the 8 bytes of the item `item`, and returns whether the device did.
fn write(item: u16, value: u64) -> bool {
    let physical = |at: *const u8| boot::physical(at as u64);
    FEATURES.store(value.to_le(), Ordering::Release);
    let features = physical((&raw const FEATURES).cast());
    ACCESS.address.store(features.to_be(), Ordering::Release);
    ACCESS.length.store(8u32.to_be(), Ordering::Release);
    let control = u32::from(item) << 16 | SELECT | WRITE;
    ACCESS.control.store(control.to_be(), Ordering::Release);
    let access = physical((&raw const ACCESS).cast());
    // SAFETY: the write only sets the address's high half.
    unsafe { x86::outl(DMA, ((access >> 32) as u32).to_be()) };
    // SAFETY: the device reads the 8 bytes and clears the access's control, both in the payload's
    // statics, before the write ends. So the compiler must know that the write touches memory.
    unsafe {
        asm!(
            "out dx, eax",
            in("dx") DMA + 4,
            in("eax") (access as u32).to_be(),
            options(nostack, preserves_flags)
        )
    };
    ACCESS.control.load(Ordering::Acquire) == 0
}
