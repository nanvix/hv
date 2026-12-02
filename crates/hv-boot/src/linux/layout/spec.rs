// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a valid layout of the root's memory is.

use vstd::prelude::*;

use super::{END_4G, LOW_END, Layout, Loaded, PAGE, PLACE_END};
use crate::linux::header::{SetupHeader, XLF_CAN_BE_LOADED_ABOVE_4G};
use crate::linux::place::Span;

verus! {

/// The kernel can lie above 4 GiB, and so can its initrd.
pub open spec fn above_4g(header: SetupHeader) -> bool {
    header.xloadflags & XLF_CAN_BE_LOADED_ABOVE_4G != 0
}

/// The end of the memory where the kernel's window may lie.
pub open spec fn kernel_end(header: SetupHeader) -> int {
    if above_4g(header) {
        PLACE_END as int
    } else {
        END_4G as int
    }
}

/// The end of the memory where the initrd may lie.
pub open spec fn initrd_end(header: SetupHeader) -> int {
    if above_4g(header) {
        PLACE_END as int
    } else {
        header.initrd_addr_max + 1
    }
}

/// The spans are in ascending order: each ends at or before the next one starts.
pub open spec fn ascending(free: Seq<Span>) -> bool {
    forall|i: int, j: int|
        #![trigger free[i], free[j]]
        0 <= i < j < free.len() ==> free[i].end <= free[j].start
}

/// `span` lies inside one span of `free`.
pub open spec fn in_free(free: Seq<Span>, span: Span) -> bool {
    exists|i: int|
        0 <= i < free.len() && #[trigger] free[i].covers(span.start as int, span.end as int)
}

/// The two spans share no address.
pub open spec fn apart(a: Span, b: Span) -> bool {
    !a.overlaps(b.start as int, b.end as int)
}

/// `span` shares no address with anything that hvloader loaded.
pub open spec fn clear_of(span: Span, loaded: Loaded) -> bool {
    apart(span, loaded.kernel) && apart(span, loaded.initrd) && apart(span, loaded.cmdline)
}

/// `span` holds `size` bytes from a page boundary, in free RAM between 1 MiB and 4 GiB.
pub open spec fn block(free: Seq<Span>, span: Span, size: u64) -> bool {
    &&& span.end == span.start + size
    &&& span.start as int % PAGE as int == 0
    &&& LOW_END <= span.start && span.end <= END_4G
    &&& in_free(free, span)
}

/// The kernel gets the initrd as hvloader loaded it if there's none, or if it lies between 1 MiB
/// and the kernel's limit; otherwise it gets a copy of the same size, page-aligned within those
/// bounds, in free RAM.
pub open spec fn initrd_ok(
    header: SetupHeader,
    free: Seq<Span>,
    loaded: Span,
    initrd: Span,
) -> bool {
    if loaded.start >= loaded.end || (LOW_END <= loaded.start && loaded.end <= initrd_end(header)) {
        initrd == loaded
    } else {
        &&& initrd.end - initrd.start == loaded.end - loaded.start
        &&& initrd.start as int % PAGE as int == 0
        &&& LOW_END <= initrd.start && initrd.end <= initrd_end(header)
        &&& in_free(free, initrd)
    }
}

/// `layout` puts the kernel described by `header` where the boot protocol lets it run as loaded,
/// gives it an initrd it can use, and puts the boot and firmware blocks in free RAM below 4 GiB.
/// No two of them share an address, and only the initrd can be something that hvloader loaded.
pub open spec fn valid(
    header: SetupHeader,
    free: Seq<Span>,
    loaded: Loaded,
    boot_size: u64,
    firmware_size: u64,
    layout: Layout,
) -> bool {
    let Layout { kernel, initrd, boot, firmware } = layout;
    &&& kernel.start as int % header.kernel_alignment as int == 0
    &&& header.pref_address <= kernel.start && LOW_END <= kernel.start
    &&& kernel.end == kernel.start + header.init_size && kernel.end <= kernel_end(header)
    &&& in_free(free, kernel)
    &&& initrd_ok(header, free, loaded.initrd, initrd)
    &&& block(free, boot, boot_size)
    &&& block(free, firmware, firmware_size)
    &&& clear_of(kernel, loaded)
    &&& initrd == loaded.initrd || clear_of(initrd, loaded)
    &&& apart(initrd, kernel)
    &&& clear_of(boot, loaded) && apart(boot, kernel) && apart(boot, initrd)
    &&& clear_of(firmware, loaded) && apart(firmware, kernel) && apart(firmware, initrd)
    &&& apart(firmware, boot)
}

} // verus!
