// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the processor makes of the bitmaps, by hv-hwspec's model of its lookups
//! (`vmx::exits`, SDM Vol. 3C §27.6.4, §27.6.9, §28.1.3), is what the filter says: where physical
//! memory holds the bitmaps at the addresses that the controls name, an access exits exactly where
//! `spec::view_of` says that it does. The words' bits are hv's own layout (`spec::msr_bit`), so
//! these lemmas are what ties it to the processor's.

use hv_hwspec::addr::{PhysAddr, PhysMem};
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::exits::{io_access_exits, io_bitmap_bit, msr_access_exits, msr_bitmap_offset};
use vstd::prelude::*;

use crate::filter::Filter;
use crate::filter::spec::{bit_set, covered, holds, msr_bit, view_of};

verus! {

/// RDMSR (`write` false) or WRMSR (`write` true) of MSR `m` exits exactly where the filter of MSR
/// bitmap `msr` says, under controls `c` that turn the bitmap on, in physical memory `pm` that
/// holds it where `c` says that it is.
pub proof fn lemma_msr_exits(
    pm: PhysMem,
    c: VmcsControls,
    io: Seq<u64>,
    msr: Seq<u64>,
    m: u32,
    write: bool,
)
    requires
        c.msr_bitmaps(),
        msr.len() == 512,
        holds(pm, c.msr_bitmap, msr),
    ensures
        msr_access_exits(pm, c, m, write) == (view_of(io, msr).msr)(m, write),
{
    if covered(m) {
        let n = (m & 0x1fff) as u64;
        assert(m & 0x1fff == m % 0x2000) by (bit_vector);
        let offset = msr_bitmap_offset(m, write);
        let i = msr_bit(m, write);
        assert(i == 8 * offset + n);
        assert(i / 64 == offset / 8 + n / 64 && i % 64 == n % 64);
        assert(pm((c.msr_bitmap + 8 * (i / 64)) as u64) == msr[i / 64]);
        assert((c.msr_bitmap + offset) as u64 + n / 64 * 8 == c.msr_bitmap + 8 * (i / 64));
    }
}

/// Some physical memory holds the MSR bitmap of filter `f`, as every filter keeps its invariant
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

/// The processor's bit for port `p` is the filter's, for I/O bitmaps `io`, in physical memory `pm`
/// that holds them from where controls `c` say that I/O bitmap A is, with I/O bitmap B, the second
/// half, where `c` say that it is.
proof fn lemma_io_bit(pm: PhysMem, c: VmcsControls, io: Seq<u64>, p: u64)
    requires
        c.io_bitmap_b == c.io_bitmap_a + 0x1000,
        io.len() == 1024,
        holds(pm, c.io_bitmap_a, io),
        p < 0x1_0000,
    ensures
        io_bitmap_bit(pm, c, p) == bit_set(io, p as int),
{
    let w = p as int / 64;
    assert(pm((c.io_bitmap_a + 8 * w) as u64) == io[w]);
    if p >= 0x8000 {
        let q = (p - 0x8000) as u64;
        assert(q as int / 64 == w - 512 && q % 64 == p % 64);
    }
}

/// An IN, INS, OUT, or OUTS that accesses the `size` ports from `port`, 1, 2, or 4, exits exactly
/// where the filter of I/O bitmaps `io` says (hv-virt's `Filter::port_io_exits`), one that wraps
/// past port FFFFh included, under controls `c` that turn the bitmaps on, in physical memory `pm`
/// that holds them where `c` says that they are.
pub proof fn lemma_port_exits(
    pm: PhysMem,
    c: VmcsControls,
    io: Seq<u64>,
    msr: Seq<u64>,
    port: u16,
    size: u8,
)
    requires
        c.io_bitmaps(),
        c.io_bitmap_b == c.io_bitmap_a + 0x1000,
        io.len() == 1024,
        holds(pm, c.io_bitmap_a, io),
        size == 1 || size == 2 || size == 4,
    ensures
        io_access_exits(pm, c, port, size as u64) == view_of(io, msr).port_io_exits(port, size),
{
    if port + size <= 0x1_0000 {
        assert forall|p: u64| port <= p < port + size implies #[trigger] io_bitmap_bit(pm, c, p)
            == bit_set(io, p as int) by {
            lemma_io_bit(pm, c, io, p);
        }
        if view_of(io, msr).port_io_exits(port, size) {
            if bit_set(io, port as int) {
                assert(io_bitmap_bit(pm, c, port as u64));
            } else if size >= 2 && bit_set(io, port + 1) {
                assert(io_bitmap_bit(pm, c, (port + 1) as u64));
            } else if size >= 4 && bit_set(io, port + 2) {
                assert(io_bitmap_bit(pm, c, (port + 2) as u64));
            } else {
                assert(io_bitmap_bit(pm, c, (port + 3) as u64));
            }
        }
    }
}

/// A guest's access to an MSR exits exactly where filter `f` says, as in `lemma_filter`: `pm` needs
/// to hold only the MSR bitmap for that.
pub proof fn lemma_msr_filter(pm: PhysMem, c: VmcsControls, f: Filter)
    requires
        c.msr_bitmaps(),
        c.msr_bitmap == f.msr_pa(),
        f.msr_in_memory(pm),
    ensures
        forall|m: u32, write: bool| #[trigger]
            msr_access_exits(pm, c, m, write) == (f@.msr)(m, write),
{
    assert forall|m: u32, write: bool| #[trigger]
        msr_access_exits(pm, c, m, write) == (f@.msr)(m, write) by {
        lemma_msr_exits(pm, c, f.io@, f.msr@, m, write);
    }
}

/// An access of a guest exits exactly where filter `f` says, under controls `c` that turn the I/O
/// bitmaps and the MSR bitmap on and name `f`'s, in physical memory `pm` that holds them there: so
/// `f`'s view says what the processor does.
pub proof fn lemma_filter(pm: PhysMem, c: VmcsControls, f: Filter)
    requires
        c.io_bitmaps() && c.msr_bitmaps(),
        f.named_by(c),
        f.in_memory(pm),
    ensures
        forall|m: u32, write: bool| #[trigger]
            msr_access_exits(pm, c, m, write) == (f@.msr)(m, write),
        forall|port: u16, size: u8|
            size == 1 || size == 2 || size == 4 ==> #[trigger] io_access_exits(
                pm,
                c,
                port,
                size as u64,
            ) == f@.port_io_exits(port, size),
{
    lemma_msr_filter(pm, c, f);
    assert forall|port: u16, size: u8|
        size == 1 || size == 2 || size == 4 implies #[trigger] io_access_exits(
        pm,
        c,
        port,
        size as u64,
    ) == f@.port_io_exits(port, size) by {
        lemma_port_exits(pm, c, f.io@, f.msr@, port, size);
    }
}

} // verus!
