// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a valid BootInfo record is, and the layout that it describes.

use vstd::prelude::*;

use hv_abi_verus::boot::{BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo, PAGE_SIZE, PhysRange};

use super::{BOOT_INFO_SIZE, Frames, LOW_MEMORY_END, Layout};
use crate::map::spec::{count, descriptor, kind};
use crate::map::{Descriptor, Kind};

verus! {

impl Frames {
    /// The range holds no frame.
    pub open spec fn is_empty(self) -> bool {
        self.end <= self.start
    }

    /// The range holds frame `frame`.
    pub open spec fn contains(self, frame: nat) -> bool {
        self.start <= frame < self.end
    }

    /// The ranges share no frame.
    pub open spec fn disjoint(self, other: Frames) -> bool {
        self.is_empty() || other.is_empty() || self.end <= other.start || other.end <= self.start
    }
}

/// The frames that hold the `len` bytes at the page-aligned address `base`.
pub open spec fn frames(base: u64, len: nat) -> Frames {
    let start = base as nat / PAGE_SIZE as nat;
    Frames {
        start: start as u64,
        end: (start + (len + (PAGE_SIZE - 1) as nat) / PAGE_SIZE as nat) as u64,
    }
}

/// The `len` bytes at `base` start on a page and end at or below the frame `limit`.
pub open spec fn placed(base: u64, len: nat, limit: nat) -> bool {
    &&& base as nat % PAGE_SIZE as nat == 0
    &&& base as nat + len <= limit * PAGE_SIZE as nat
}

/// `range`, one of hv's, is nonempty, whole pages, and placed below the frame `limit`.
pub open spec fn hv_range(range: PhysRange, limit: nat) -> bool {
    &&& range.size > 0
    &&& range.size as nat % PAGE_SIZE as nat == 0
    &&& placed(range.base, range.size as nat, limit)
}

/// The layout that `boot` describes. The command line's range includes its NUL.
pub open spec fn layout(boot: BootInfo) -> Layout {
    Layout {
        image: frames(boot.hv.image.base, boot.hv.image.size as nat),
        pool: frames(boot.hv.pool.base, boot.hv.pool.size as nat),
        trampoline: frames(boot.hv.ap_trampoline.base, boot.hv.ap_trampoline.size as nat),
        page_tables: frames(boot.entry.page_tables.base, boot.entry.page_tables.size as nat),
        kernel: frames(boot.root.kernel.base, boot.root.kernel.size as nat),
        initrd: frames(boot.root.initrd.base, boot.root.initrd.size as nat),
        cmdline: frames(boot.root.cmdline.base, boot.root.cmdline.size as nat + 1),
    }
}

impl Layout {
    /// Every range, in `Range`'s order.
    pub open spec fn ranges(self) -> Seq<Frames> {
        seq![
            self.image,
            self.pool,
            self.trampoline,
            self.page_tables,
            self.kernel,
            self.initrd,
            self.cmdline,
        ]
    }

    /// hv's ranges, which it keeps for good.
    pub open spec fn hv(self) -> Seq<Frames> {
        self.ranges().take(4)
    }
}

/// A RAM descriptor holds every frame of `frames`.
pub open spec fn holds(d: Descriptor, frames: Frames) -> bool {
    &&& kind(d.memory_type, d.attribute) == Kind::Ram
    &&& d.first() <= frames.start
    &&& frames.end <= d.end()
}

/// One RAM descriptor of `map` holds every frame of `frames`.
pub open spec fn in_ram(map: Seq<u8>, size: nat, frames: Frames) -> bool {
    exists|i: int| 0 <= i < count(map, size) && #[trigger] holds(descriptor(map, size, i), frames)
}

/// `boot` is a valid BootInfo record for hv linked at `image_virt` and spanning `image_size`
/// bytes, on a platform whose physical addresses reach the frame `limit`. Its memory map is
/// `map`, and its command line, with the NUL, is `cmdline`.
pub open spec fn valid(
    boot: BootInfo,
    map: Seq<u8>,
    cmdline: Seq<u8>,
    limit: nat,
    image_virt: u64,
    image_size: u64,
) -> bool {
    let size = boot.memory_map.descriptor_size as nat;
    let layout = layout(boot);
    &&& boot.magic == BOOT_INFO_MAGIC && boot.version == BOOT_INFO_VERSION
    &&& boot.size == BOOT_INFO_SIZE
    &&& map.len() == boot.memory_map.size
    &&& crate::map::spec::valid(map, size, boot.memory_map.descriptor_version, limit)
    &&& hv_range(boot.hv.image, limit) && hv_range(boot.hv.pool, limit)
    &&& hv_range(boot.hv.ap_trampoline, limit) && hv_range(boot.entry.page_tables, limit)
    &&& boot.hv.ap_trampoline.base as nat + boot.hv.ap_trampoline.size as nat <= LOW_MEMORY_END
    &&& boot.entry.image_virt == image_virt && boot.hv.image.size >= image_size
    &&& boot.root.kernel.size > 0 && placed(
        boot.root.kernel.base,
        boot.root.kernel.size as nat,
        limit,
    )
    &&& boot.root.initrd.size == 0 || placed(
        boot.root.initrd.base,
        boot.root.initrd.size as nat,
        limit,
    )
    &&& placed(boot.root.cmdline.base, boot.root.cmdline.size as nat + 1, limit)
    &&& cmdline.len() == boot.root.cmdline.size as nat + 1
    &&& cmdline.last() == 0
    &&& forall|i: int, j: int|
        #![trigger layout.ranges()[i], layout.ranges()[j]]
        0 <= i < j < 7 ==> layout.ranges()[i].disjoint(layout.ranges()[j])
    &&& forall|i: int|
        0 <= i < 7 && !(#[trigger] layout.ranges()[i]).is_empty() ==> in_ram(
            map,
            size,
            layout.ranges()[i],
        )
}

} // verus!
