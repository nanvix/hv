// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: P2SB's memory range is aligned to its size, and the windows that hv keeps hold exactly
//! what it means to keep.

use vstd::prelude::*;

use super::spec::{held, kept, range};
use super::*;

verus! {

/// The range that P2SB's base register gives is aligned to its size, and DMIC lies in it, at a
/// doubleword.
pub proof fn lemma_range(chipset: Chipset, low: u32, high: u32, end: u64)
    ensures
        range(chipset, low, high, end) matches Some((base, size)) ==> {
            &&& size == NARROW || size == WIDE
            &&& base % size == 0
            &&& (base + DMIC) % 4 == 0
            &&& size == WIDE ==> chipset.desktop
        },
{
    let base = ((high as u64) << 32u64) | ((low & 0xff00_0000) as u64);
    assert(base % 0x100_0000 == 0) by (bit_vector)
        requires
            base == ((high as u64) << 32u64) | ((low & 0xff00_0000) as u64),
    ;
    if low & 0x0f00_0000 == 0 {
        assert(base % 0x1000_0000 == 0) by (bit_vector)
            requires
                base == ((high as u64) << 32u64) | ((low & 0xff00_0000) as u64),
                low & 0x0f00_0000 == 0,
        ;
    }
}

/// The bytes of the windows' orders.
pub proof fn lemma_sizes()
    ensures
        0x1000u64 << 5u64 == 2 * PORT_BYTES,
        0x1000u64 << 12u64 == NARROW,
        0x1000u64 << 13u64 == 2 * NARROW,
        0x1000u64 << 14u64 == 4 * NARROW,
        0x1000u64 << 15u64 == 8 * NARROW,
{
    assert(0x1000u64 << 5u64 == 0x2_0000) by (bit_vector);
    assert(0x1000u64 << 12u64 == 0x100_0000) by (bit_vector);
    assert(0x1000u64 << 13u64 == 0x200_0000) by (bit_vector);
    assert(0x1000u64 << 14u64 == 0x400_0000) by (bit_vector);
    assert(0x1000u64 << 15u64 == 0x800_0000) by (bit_vector);
}

/// `windows`, `Found::windows`' for the range of `size` bytes from `base` on, lie in the range, and
/// hold what hv keeps of it, and nothing else.
pub proof fn lemma_windows(base: int, size: int, windows: Seq<Window>)
    requires
        size == NARROW || size == WIDE,
        windows.len() == if size == WIDE {
            7int
        } else {
            3
        },
        windows[0].base == base + 0xba_0000 && windows[0].order == 5,
        windows[1].base == base + 0xbc_0000 && windows[1].order == 5,
        windows[2].base == base + 0xfe_0000 && windows[2].order == 5,
        size == WIDE ==> {
            &&& windows[3].base == base + NARROW && windows[3].order == 12
            &&& windows[4].base == base + 2 * NARROW && windows[4].order == 13
            &&& windows[5].base == base + 4 * NARROW && windows[5].order == 14
            &&& windows[6].base == base + 8 * NARROW && windows[6].order == 15
        },
    ensures
        forall|i: int|
            #![trigger windows[i]]
            0 <= i < windows.len() ==> {
                &&& base <= windows[i].base
                &&& windows[i].end() <= base + size
                &&& windows[i].order < 16
            },
        forall|a: int| held(windows, a) <==> #[trigger] kept(base, size, a),
{
    lemma_sizes();
    assert forall|i: int| #![trigger windows[i]] 0 <= i < windows.len() implies {
        &&& base <= windows[i].base
        &&& windows[i].end() <= base + size
        &&& windows[i].order < 16
    } by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6);
    }
    assert forall|a: int| held(windows, a) <==> #[trigger] kept(base, size, a) by {
        let offset = a - base;
        let port = offset / 0x1_0000;
        assert(port * 0x1_0000 <= offset < (port + 1) * 0x1_0000);
        if held(windows, a) {
            let i = choose|i: int|
                #![trigger windows[i]]
                0 <= i < windows.len() && windows[i].base <= a < windows[i].end();
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6);
        }
        if kept(base, size, a) {
            if port < 0xbc {
                assert(windows[0].base <= a < windows[0].end());
            } else if port <= 0xbd {
                assert(windows[1].base <= a < windows[1].end());
            } else if offset < NARROW {
                assert(windows[2].base <= a < windows[2].end());
            } else if offset < 2 * NARROW {
                assert(windows[3].base <= a < windows[3].end());
            } else if offset < 4 * NARROW {
                assert(windows[4].base <= a < windows[4].end());
            } else if offset < 8 * NARROW {
                assert(windows[5].base <= a < windows[5].end());
            } else {
                assert(windows[6].base <= a < windows[6].end());
            }
        }
    }
}

} // verus!
