// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The device table that the AMD IOMMUs share (docs/architecture/boot.md, "AMD-Vi first"): 64K
//! entries, one for each DeviceID of PCI segment 0, each of which sends its device to the root
//! identity domain (§2.2.2.1). hv writes it before it turns any IOMMU on, and never changes it.

use hv_paging::mem::TableMem;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The device table's entries, one for each DeviceID (§2.2.2), and the frames that they fill: 32
/// bytes each, 128 to a frame, the 2 MBytes that `regs::dev_tab` describes.
pub const ENTRIES: u64 = 0x1_0000;

pub const FRAMES: u64 = 512;

/// The DomainID that every entry names (bits 79:64), the root identity domain's, whose
/// translations a drain invalidates (`AmdVi::drain`).
pub const DOMAIN: u16 = 1;

/// The entry that sends a device to the root identity domain, whose I/O page tables' root is at
/// `root`, with SysMgt `sysmgt`: its bits 63:0 and 127:64. SE, SA, and Cache are clear, so the
/// IOMMU logs the device's faults and has no cache hint. Its bits 255:128, the interrupt remapping
/// fields, are zero, IV among them, so its interrupts pass unmapped (Table 9).
pub fn entry(root: u64, sysmgt: u64) -> (e: (u64, u64))
    requires
        root & 0xfff == 0,
        root < 0x10_0000_0000_0000,
        sysmgt <= 3,
    ensures
        e == (spec::lo(root), spec::hi(sysmgt)),
{
    (root | 0x6000_0000_0000_0803u64, (sysmgt << 40u64) | DOMAIN as u64)
}

/// The device table: the `FRAMES` frames of `mem` from `base` on.
pub struct DevTab<M: TableMem> {
    // Nothing reads the table's memory: the table holds it, so that nothing else writes it.
    #[allow(dead_code)]
    mem: M,
    base: u64,
}

impl<M: TableMem> DevTab<M> {
    pub closed spec fn spec_base(&self) -> u64 {
        self.base
    }

    /// The table's base, which `regs::dev_tab` describes to every IOMMU.
    pub fn base(&self) -> (base: u64)
        ensures
            base == self.spec_base(),
    {
        self.base
    }

    pub closed spec fn contents(&self) -> Map<u64, Seq<u64>> {
        self.mem.contents()
    }

    /// The entry of every DeviceID `d` sends it to the root identity domain at `root`, with
    /// SysMgt `sysmgt[d]`. The table's base is 4-KByte aligned, its frames lie below 2^52, and its
    /// memory holds them and no other frame.
    pub closed spec fn holds(&self, root: u64, sysmgt: Seq<u8>) -> bool {
        &&& self.mem.inv()
        &&& self.base & 0xfff == 0
        &&& self.base <= 0x10_0000_0000_0000 - FRAMES * 0x1000
        &&& forall|t: u64| #[trigger]
            self.mem.contents().contains_key(t) ==> spec::among(self.base, FRAMES as int, t)
        &&& forall|k: int, j: int|
            0 <= k < FRAMES && 0 <= j < 128 ==> #[trigger] spec::holds_slot(
                self.mem.contents(),
                self.base,
                k,
                j,
                root,
                sysmgt[k * 128 + j] as u64,
            )
    }
}

/// Writes the device table in the `FRAMES` frames from `base` on, which `mem`, empty, adopts: the
/// entry of every DeviceID `d` sends it to the root identity domain at `root`, with SysMgt
/// `sysmgt[d]`, the value that IVRS gives it (Table 106), or 00b.
pub fn build<M: TableMem>(mem: M, base: u64, root: u64, sysmgt: &[u8]) -> (t: DevTab<M>)
    requires
        mem.inv(),
        base & 0xfff == 0,
        base <= 0x10_0000_0000_0000 - FRAMES * 0x1000,
        mem.contents().dom() == Set::<u64>::empty(),
        root & 0xfff == 0,
        root < 0x10_0000_0000_0000,
        sysmgt.len() == ENTRIES,
        forall|d: int| 0 <= d < ENTRIES ==> #[trigger] sysmgt[d] <= 3,
    ensures
        t.holds(root, sysmgt@),
        t.spec_base() == base,
{
    let mut mem = mem;
    let mut f: u64 = 0;
    while f < FRAMES
        invariant
            mem.inv(),
            f <= FRAMES,
            base & 0xfff == 0,
            base <= 0x10_0000_0000_0000 - FRAMES * 0x1000,
            root & 0xfff == 0,
            root < 0x10_0000_0000_0000,
            sysmgt.len() == ENTRIES,
            forall|d: int| 0 <= d < ENTRIES ==> #[trigger] sysmgt[d] <= 3,
            forall|k: int|
                f <= k < FRAMES ==> !mem.contents().contains_key(#[trigger] spec::frame(base, k)),
            forall|t: u64| #[trigger]
                mem.contents().contains_key(t) ==> spec::among(base, f as int, t),
            forall|k: int, j: int|
                0 <= k < f && 0 <= j < 128 ==> #[trigger] spec::holds_slot(
                    mem.contents(),
                    base,
                    k,
                    j,
                    root,
                    sysmgt@[k * 128 + j] as u64,
                ),
        decreases FRAMES - f,
    {
        let frame = base + f * 0x1000;
        proof {
            assert(frame % 0x1000 == 0) by (bit_vector)
                requires
                    frame == base + f * 0x1000,
                    base & 0xfff == 0,
                    f < 512,
                    base <= 0x10_0000_0000_0000 - 0x20_0000,
            ;
            assert(frame == spec::frame(base, f as int));
            assert(!mem.contents().contains_key(spec::frame(base, f as int)));
        }
        let ghost adopted = mem.contents();
        mem.adopt(frame);
        proof {
            assert(frame == spec::frame(base, f as int));
            assert forall|k: int| f < k < FRAMES implies !mem.contents().contains_key(
                #[trigger] spec::frame(base, k),
            ) by {
                assert(spec::frame(base, k) != frame);
            }
            assert forall|k: int, j: int|
                0 <= k < f && 0 <= j < 128 implies #[trigger] spec::holds_slot(
                mem.contents(),
                base,
                k,
                j,
                root,
                sysmgt@[k * 128 + j] as u64,
            ) by {
                assert(spec::frame(base, k) != frame);
                assert(spec::holds_slot(adopted, base, k, j, root, sysmgt@[k * 128 + j] as u64));
            }
            assert forall|t: u64| #[trigger] mem.contents().contains_key(t) implies spec::among(
                base,
                f + 1,
                t,
            ) by {
                if t != frame {
                    assert(adopted.contains_key(t));
                }
            }
        }
        let mut i: u64 = 0;
        while i < 128
            invariant
                mem.inv(),
                f < FRAMES,
                i <= 128,
                frame == spec::frame(base, f as int),
                base <= 0x10_0000_0000_0000 - FRAMES * 0x1000,
                mem.contents().contains_key(frame),
                mem.contents()[frame].len() == 512,
                root & 0xfff == 0,
                root < 0x10_0000_0000_0000,
                sysmgt.len() == ENTRIES,
                forall|d: int| 0 <= d < ENTRIES ==> #[trigger] sysmgt[d] <= 3,
                forall|k: int|
                    f < k < FRAMES ==> !mem.contents().contains_key(
                        #[trigger] spec::frame(base, k),
                    ),
                forall|t: u64| #[trigger]
                    mem.contents().contains_key(t) ==> spec::among(base, f + 1, t),
                forall|k: int, j: int|
                    0 <= k < FRAMES && 0 <= j < 128 && (k < f || (k == f && j < i))
                        ==> #[trigger] spec::holds_slot(
                        mem.contents(),
                        base,
                        k,
                        j,
                        root,
                        sysmgt@[k * 128 + j] as u64,
                    ),
            decreases 128 - i,
        {
            let ghost before = mem.contents();
            let (lo, hi) = entry(root, sysmgt[(f * 128 + i) as usize] as u64);
            mem.write(frame, 4 * i, lo);
            mem.write(frame, 4 * i + 1, hi);
            mem.write(frame, 4 * i + 2, 0);
            mem.write(frame, 4 * i + 3, 0);
            proof {
                assert forall|k: int, j: int|
                    0 <= k < FRAMES && 0 <= j < 128 && (k < f || (k == f && j
                        <= i)) implies #[trigger] spec::holds_slot(
                    mem.contents(),
                    base,
                    k,
                    j,
                    root,
                    sysmgt@[k * 128 + j] as u64,
                ) by {
                    if k == f && j == i {
                        assert(sysmgt@[k * 128 + j] == sysmgt[(f * 128 + i) as int]);
                    } else {
                        assert(spec::holds_slot(
                            before,
                            base,
                            k,
                            j,
                            root,
                            sysmgt@[k * 128 + j] as u64,
                        ));
                    }
                }
            }
            i += 1;
        }
        f += 1;
    }
    DevTab { mem, base }
}

} // verus!
