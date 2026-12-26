// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a valid BootInfo record is, and the layout that it describes.

use vstd::prelude::*;

use hv_abi_verus::boot::{
    BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo, Framebuffer, PAGE_SIZE, PERSISTENT_LOG_PAGES,
    PhysRange, pixel_format,
};

use super::{
    BOOT_INFO_SIZE, Frames, IDENTITY_MIN, LARGE_PAGE, LOW_MEMORY_END, LOWER_HALF_END, Layout,
};
use crate::map::spec::{count, descriptor, kind, may_be_ram};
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

/// The frames that hold any of the `len` bytes at `base`, which needn't be page-aligned: none if
/// `len` is 0.
pub open spec fn covering(base: u64, len: nat) -> Frames {
    let start = base as nat / PAGE_SIZE as nat;
    let end = base as nat + len;
    Frames {
        start: start as u64,
        end: if len == 0 {
            start as u64
        } else {
            ((end + (PAGE_SIZE - 1) as nat) / PAGE_SIZE as nat) as u64
        },
    }
}

/// The `len` bytes at `base` end at or below the frame `limit`.
pub open spec fn within(base: u64, len: nat, limit: nat) -> bool {
    base as nat + len <= limit * PAGE_SIZE as nat
}

/// `range`, one of hv's, is nonempty, whole pages, and placed below the frame `limit`.
pub open spec fn hv_range(range: PhysRange, limit: nat) -> bool {
    &&& range.size > 0
    &&& range.size as nat % PAGE_SIZE as nat == 0
    &&& placed(range.base, range.size as nat, limit)
}

/// The persistent log region `range` is empty, or [`PERSISTENT_LOG_PAGES`] pages that are one of
/// hv's ranges.
pub open spec fn log_range(range: PhysRange, limit: nat) -> bool {
    range.size == 0 || (range.size == PERSISTENT_LOG_PAGES * PAGE_SIZE && hv_range(range, limit))
}

/// The layout that `boot`, at the address `boot_info`, describes. The command line's range
/// includes its NUL.
pub open spec fn layout(boot: BootInfo, boot_info: u64) -> Layout {
    Layout {
        image: frames(boot.hv.image.base, boot.hv.image.size as nat),
        pool: frames(boot.hv.pool.base, boot.hv.pool.size as nat),
        trampoline: frames(boot.hv.ap_trampoline.base, boot.hv.ap_trampoline.size as nat),
        persistent_log: frames(boot.hv.persistent_log.base, boot.hv.persistent_log.size as nat),
        page_tables: frames(boot.entry.page_tables.base, boot.entry.page_tables.size as nat),
        stack: frames(boot.entry.stack.base, boot.entry.stack.size as nat),
        boot_info: covering(boot_info, BOOT_INFO_SIZE as nat),
        memory_map: covering(boot.memory_map.base, boot.memory_map.size as nat),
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
            self.persistent_log,
            self.page_tables,
            self.stack,
            self.boot_info,
            self.memory_map,
            self.kernel,
            self.initrd,
            self.cmdline,
        ]
    }

    /// The ranges that hv keeps for good: its own, and the memory that hvloader hands over with
    /// them, so that nothing hv may still read becomes the root's RAM.
    pub open spec fn hv(self) -> Seq<Frames> {
        self.ranges().take(8)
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

/// No two of the 11 `ranges` share a frame, and one RAM descriptor of `map` holds each nonempty
/// one: the ranges' part of [`valid`]. Opaque, so that only the proofs that need its ranges
/// instantiate them: in `validate`'s, they and the map's descriptors instantiate each other.
#[verifier::opaque]
pub open spec fn apart_in_ram(ranges: Seq<Frames>, map: Seq<u8>, size: nat) -> bool {
    &&& forall|i: int, j: int|
        #![trigger ranges[i], ranges[j]]
        0 <= i < j < 11 ==> ranges[i].disjoint(ranges[j])
    &&& forall|i: int|
        0 <= i < 11 && !(#[trigger] ranges[i]).is_empty() ==> in_ram(map, size, ranges[i])
}

/// No descriptor of `map` whose memory may become the root's RAM holds a frame of `frames`.
pub open spec fn outside_ram(map: Seq<u8>, size: nat, frames: Frames) -> bool {
    forall|i: int|
        0 <= i < count(map, size) && may_be_ram((#[trigger] descriptor(map, size, i)).kind())
            ==> frames.is_empty() || descriptor(map, size, i).end() <= frames.start || frames.end
            <= descriptor(map, size, i).first()
}

/// `mask` is one run of set bits.
pub open spec fn contiguous(mask: u32) -> bool {
    mask != 0 && (mask | mask.wrapping_sub(1)).wrapping_add(1) & mask == 0
}

/// The color masks of a bit-mask framebuffer are runs of bits that don't overlap each other or
/// the reserved mask.
pub open spec fn masks(fb: Framebuffer) -> bool {
    &&& contiguous(fb.red_mask) && contiguous(fb.green_mask) && contiguous(fb.blue_mask)
    &&& fb.red_mask & fb.green_mask == 0 && fb.red_mask & fb.blue_mask == 0
    &&& fb.green_mask & fb.blue_mask == 0
    &&& (fb.red_mask | fb.green_mask | fb.blue_mask) & fb.reserved_mask == 0
}

/// The frames that hold the framebuffer, whose base needn't be page-aligned.
pub open spec fn framebuffer_frames(fb: Framebuffer) -> Frames {
    covering(fb.memory.base, fb.memory.size as nat)
}

/// The framebuffer is absent, or a valid mode of 32-bit pixels outside the memory that may become
/// the root's RAM.
pub open spec fn framebuffer(fb: Framebuffer, map: Seq<u8>, size: nat) -> bool {
    fb.memory.size == 0 || {
        &&& fb.width > 0 && fb.height > 0 && fb.stride >= fb.width
        &&& fb.stride as nat * fb.height as nat * 4 <= fb.memory.size as nat
        &&& fb.memory.base as nat + fb.memory.size as nat <= u64::MAX
        &&& fb.format.0 == pixel_format::RGB.0 || fb.format.0 == pixel_format::BGR.0 || (fb.format.0
            == pixel_format::BITMASK.0 && masks(fb))
        &&& outside_ram(map, size, framebuffer_frames(fb))
    }
}

/// The entry identity map is 2 MiB-aligned and covers 4 GiB, every descriptor whose memory may
/// become the root's RAM, and the framebuffer.
pub open spec fn identity(boot: BootInfo, map: Seq<u8>, size: nat) -> bool {
    let end = boot.entry.identity_end as nat;
    &&& end % LARGE_PAGE as nat == 0
    &&& end >= IDENTITY_MIN
    &&& end <= LOWER_HALF_END
    &&& forall|i: int|
        0 <= i < count(map, size) && may_be_ram((#[trigger] descriptor(map, size, i)).kind())
            ==> descriptor(map, size, i).end() * PAGE_SIZE as nat <= end
    &&& boot.framebuffer.memory.size == 0 || boot.framebuffer.memory.base as nat
        + boot.framebuffer.memory.size as nat <= end
}

/// `boot`, at the address `boot_info`, is a valid BootInfo record for hv linked at `image_virt`
/// and spanning `image_size` bytes, on a platform whose physical addresses reach the frame
/// `limit`. Its memory map is `map`, and its command line, with the NUL, is `cmdline`.
pub open spec fn valid(
    boot: BootInfo,
    boot_info: u64,
    map: Seq<u8>,
    cmdline: Seq<u8>,
    limit: nat,
    image_virt: u64,
    image_size: u64,
) -> bool {
    let size = boot.memory_map.descriptor_size as nat;
    let layout = layout(boot, boot_info);
    &&& boot.magic == BOOT_INFO_MAGIC && boot.version == BOOT_INFO_VERSION
    &&& boot.size == BOOT_INFO_SIZE
    &&& map.len() == boot.memory_map.size
    &&& crate::map::spec::valid(map, size, boot.memory_map.descriptor_version, limit)
    &&& hv_range(boot.hv.image, limit) && hv_range(boot.hv.pool, limit)
    &&& hv_range(boot.hv.ap_trampoline, limit) && hv_range(boot.entry.page_tables, limit)
    &&& log_range(boot.hv.persistent_log, limit)
    &&& hv_range(boot.entry.stack, limit)
    &&& within(boot_info, BOOT_INFO_SIZE as nat, limit)
    &&& within(boot.memory_map.base, boot.memory_map.size as nat, limit)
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
        0 <= i < j < 11 ==> layout.ranges()[i].disjoint(layout.ranges()[j])
    &&& forall|i: int|
        0 <= i < 11 && !(#[trigger] layout.ranges()[i]).is_empty() ==> in_ram(
            map,
            size,
            layout.ranges()[i],
        )
    &&& framebuffer(boot.framebuffer, map, size)
    &&& identity(boot, map, size)
}

} // verus!
