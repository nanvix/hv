// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the processor makes of the permission maps, by hv-hwspec's model of its lookups
//! (`svm::intercepts`, APM Vol. 2 §15.10, §15.11), is what the filter says: where physical memory
//! holds the maps at the addresses that a VMCB's controls name, an access exits exactly where
//! `spec::view_of` says that it does, and so do the accesses that the MSRPM intercepts whatever a
//! policy says (`spec::keeps`). The words' bits are hv's own layout (`spec::msr_bit`), so these
//! lemmas are what ties it to the processor's.

use hv_hwspec::addr::{PhysAddr, PhysMem};
use hv_hwspec::svm::exit::{VMEXIT_IOIO, VMEXIT_MSR, intercepted};
use hv_hwspec::svm::intercepts::{io_exits, map_base, map_bit, msr_exits, msrpm_bit, msrpm_range};
use hv_hwspec::svm::vmcb::Control;
use vstd::prelude::*;

use crate::filter::spec::{bit_set, guarded, holds, keeps, msr_bit, view_of, wraps};
use crate::filter::{Filter, Kept};

verus! {

/// A map at page-aligned `base` is at the address that VMRUN makes of its field.
proof fn lemma_map_base(base: u64)
    requires
        base % 0x1000 == 0,
    ensures
        map_base(base) == base,
{
    assert(base & !0xfffu64 == base) by (bit_vector)
        requires
            base % 0x1000 == 0,
    ;
}

/// RDMSR (`write` false) or WRMSR (`write` true) of MSR `m` exits exactly where the filter of
/// MSRPM `msr` says, or where the MSRPM intercepts the access whatever a policy says (`keeps`),
/// which the backend completes if the filter doesn't have it exit: under controls `c` that
/// intercept MSR accesses through the MSRPM, in physical memory `pm` that holds it where `c` says
/// that it is.
pub proof fn lemma_msr_exits(
    pm: PhysMem,
    c: Control,
    io: Seq<u64>,
    msr: Seq<u64>,
    kept: Kept,
    m: u32,
    write: bool,
)
    requires
        intercepted(c, VMEXIT_MSR),
        c.msrpm_base_pa % 0x1000 == 0,
        msr.len() == 1024,
        guarded(msr),
        holds(pm, c.msrpm_base_pa, msr),
    ensures
        msr_exits(pm, c, m, write) == ((view_of(io, msr, kept).msr)(m, write) || keeps(m, write)),
{
    lemma_map_base(c.msrpm_base_pa);
    if let Some(range) = msrpm_range(m) {
        let n = msrpm_bit(range, m, write);
        assert(n == msr_bit(m, write));
        assert(pm((c.msrpm_base_pa + 8 * (n / 64)) as u64) == msr[n as int / 64]);
        assert(map_bit(pm, c.msrpm_base_pa, n) == bit_set(msr, msr_bit(m, write)));
    }
}

/// Some physical memory holds the MSRPM of filter `f`, as every filter keeps its invariant
/// (`Filter::inv`).
pub proof fn lemma_msr_held(f: Filter)
    requires
        f.inv(),
    ensures
        exists|pm: PhysMem| #[trigger] f.msr_in_memory(pm),
{
    let pm: PhysMem = |pa: PhysAddr| f.msr@[(pa - f.msr_pa()) / 8];
    assert(f.msr_in_memory(pm));
}

/// An IN, INS, OUT, or OUTS that accesses the `size` ports from `port`, 1, 2, or 4, exits exactly
/// where the filter of IOPM `io` says (hv-virt's `Filter::port_io_exits`), one that wraps past port
/// FFFFh included, whose bits past port FFFFh's `io` sets (`wraps`): under controls `c` that
/// intercept port I/O through the IOPM, in physical memory `pm` that holds it where `c` says that
/// it is.
pub proof fn lemma_port_exits(
    pm: PhysMem,
    c: Control,
    io: Seq<u64>,
    msr: Seq<u64>,
    kept: Kept,
    port: u16,
    size: u8,
)
    requires
        intercepted(c, VMEXIT_IOIO),
        c.iopm_base_pa % 0x1000 == 0,
        io.len() == 1536,
        wraps(io),
        holds(pm, c.iopm_base_pa, io),
        size == 1 || size == 2 || size == 4,
    ensures
        io_exits(pm, c, port, size as u64) == view_of(io, msr, kept).port_io_exits(port, size),
{
    let base = c.iopm_base_pa;
    lemma_map_base(base);
    assert forall|i: u64| i < size implies #[trigger] map_bit(pm, base, (port as u64 + i) as u64)
        == bit_set(io, port + i) by {
        let n = (port as u64 + i) as u64;
        assert(pm((base + 8 * (n / 64)) as u64) == io[n as int / 64]);
    }
    if port + size > 0x1_0000 {
        let i = (0x1_0000 - port) as u64;
        assert(bit_set(io, 0x1_0000));
        assert(map_bit(pm, map_base(base), (port as u64 + i) as u64));
    } else if view_of(io, msr, kept).port_io_exits(port, size) {
        let i: u64 = if bit_set(io, port as int) {
            0
        } else if size >= 2 && bit_set(io, port + 1) {
            1
        } else if size >= 4 && bit_set(io, port + 2) {
            2
        } else {
            3
        };
        assert(map_bit(pm, map_base(base), (port as u64 + i) as u64));
    }
}

/// A guest's access to an MSR exits exactly where filter `f` says, or where the MSRPM intercepts it
/// whatever a policy says (`keeps`), as in `lemma_filter`: `pm` needs to hold only the MSRPM for
/// that.
pub proof fn lemma_msr_filter(pm: PhysMem, c: Control, f: Filter)
    requires
        intercepted(c, VMEXIT_MSR),
        c.msrpm_base_pa == f.msr_pa(),
        f.msr_in_memory(pm),
    ensures
        forall|m: u32, write: bool| #[trigger]
            msr_exits(pm, c, m, write) == ((f@.msr)(m, write) || keeps(m, write)),
{
    assert forall|m: u32, write: bool| #[trigger]
        msr_exits(pm, c, m, write) == ((f@.msr)(m, write) || keeps(m, write)) by {
        lemma_msr_exits(pm, c, f.io@, f.msr@, f.kept, m, write);
    }
}

/// An access of a guest exits exactly where filter `f` says, or where the MSRPM intercepts it
/// whatever a policy says (`keeps`), under controls `c` that intercept port I/O and MSR accesses
/// through the permission maps and name `f`'s, in physical memory `pm` that holds them there: so
/// `f`'s view says what the processor does.
pub proof fn lemma_filter(pm: PhysMem, c: Control, f: Filter)
    requires
        intercepted(c, VMEXIT_IOIO) && intercepted(c, VMEXIT_MSR),
        c.iopm_base_pa == f.io_pa() && c.msrpm_base_pa == f.msr_pa(),
        f.in_memory(pm),
    ensures
        forall|m: u32, write: bool| #[trigger]
            msr_exits(pm, c, m, write) == ((f@.msr)(m, write) || keeps(m, write)),
        forall|port: u16, size: u8|
            size == 1 || size == 2 || size == 4 ==> #[trigger] io_exits(pm, c, port, size as u64)
                == f@.port_io_exits(port, size),
{
    lemma_msr_filter(pm, c, f);
    assert forall|port: u16, size: u8|
        size == 1 || size == 2 || size == 4 implies #[trigger] io_exits(pm, c, port, size as u64)
        == f@.port_io_exits(port, size) by {
        lemma_port_exits(pm, c, f.io@, f.msr@, f.kept, port, size);
    }
}

} // verus!
