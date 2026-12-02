// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the kernel's entry state and GDT hold.

use vstd::prelude::*;

use super::{
    BOOT_CS, BOOT_DS, CODE_DESCRIPTOR, CODE_RIGHTS, CR0, CR4, DATA_DESCRIPTOR, DATA_RIGHTS, EFER,
    ENTRY_64, Entry, GDT_SIZE, RFLAGS, Segment,
};
use crate::bytes::spec::le_u64;

verus! {

/// The state that the 64-bit boot protocol requires at the entry point, 0x200 past the load
/// address `kernel`: long mode with paging through hv's `tables`, interrupts disabled, RSI at the
/// boot parameters, hv's GDT loaded, CS = `__BOOT_CS`, and DS, ES, and SS = `__BOOT_DS`, both
/// flat.
pub open spec fn entry(kernel: u64, boot_params: u64, tables: u64, gdt: u64) -> Entry {
    Entry {
        rip: (kernel + ENTRY_64) as u64,
        rsi: boot_params,
        rflags: RFLAGS,
        cr0: CR0,
        cr3: tables,
        cr4: CR4,
        efer: EFER,
        gdt_base: gdt,
        gdt_limit: (GDT_SIZE - 1) as u16,
        code: Segment { selector: BOOT_CS, base: 0, limit: 0xffff_ffff, rights: CODE_RIGHTS },
        data: Segment { selector: BOOT_DS, base: 0, limit: 0xffff_ffff, rights: DATA_RIGHTS },
    }
}

/// `b` holds, at `off`, the GDT: two null descriptors, then the code and data segments'.
pub open spec fn gdt(b: Seq<u8>, off: int) -> bool {
    &&& le_u64(b, off) == 0
    &&& le_u64(b, off + 8) == 0
    &&& le_u64(b, off + 16) == CODE_DESCRIPTOR
    &&& le_u64(b, off + 24) == DATA_DESCRIPTOR
}

} // verus!
