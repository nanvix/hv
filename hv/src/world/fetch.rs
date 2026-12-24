// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's memory for the instruction fetches of a child's exits: hv-svm's, which hv's SVM wiring
//! hands it as its port (`hv_svm::fetch::Port`) beside the root's (`root::fetch::RootPort`) while
//! DispatchVp runs one of the child's VPs (`svm::Wiring`), for the child's exits that the SVM
//! backend completes; and hv-vp's, under either backend, for the exits that DispatchVp decodes
//! itself (`hv_vp::child::fetch`, through its host's `RawReader`). It's the words of the root's RAM
//! that the child's nested tables map, read through hv's direct map.
//!
//! Each read walks the child's nested tables from their root without a lock (hv-ept's `lookup_in`,
//! through `ports::space::direct_load`), and loads the word while the CPU holds back its side of
//! the shootdown protocol (`shootdown::withheld`), as DispatchVp's check of a spurious nested
//! fault walks the child's tables: a table or a frame that the walk finds stays the child's until
//! the load ends, since an unmap frees a table, or hands a frame back to the root, only once every
//! CPU that publishes the partition has acked, which a CPU that holds back hasn't. Every CPU that
//! runs the child publishes it before each entry (DispatchVp's `Host::refresh`,
//! `shootdown::enter`). A read after an unmap has hidden the page finds none, which stops the
//! fetch.
//!
//! It reads only the root's RAM, where the nested tables map it write-back: never MMIO, whose
//! reads may have side effects, nor memory that hv's direct map doesn't cover. A frame that the
//! root deposited with hv after boot is still RAM by `root::frame_kind`, which records the boot's
//! memory map, but no child's nested tables map one of hv's frames (T2, hv-partition's verified
//! invariant), so the fetch never reads a partition's metadata.

use hv_abi::boot::PAGE_SIZE;
use hv_ept::child::lookup_in;
use hv_ept::mtrr::Kind;
use hv_paging::nested::{MemType, Nested};

use crate::ports::space;
use crate::root::frame_kind;
use crate::{memory, shootdown};

/// A child's memory, for an instruction fetch: the root's RAM, as the child's nested tables map it.
pub struct ChildPort;

impl ChildPort {
    /// The 8 bytes at the guest-physical address `gpa` of the child whose nested root is `root`,
    /// for `hv_svm::fetch::Port::read_u64` and hv-guest's `RawReader::read`: `gpa` is 8-byte
    /// aligned; the result is `Some` only where the word is readable, and then it's the word that
    /// the child's memory holds at `gpa`, read once. An unmap may hide the word between two reads,
    /// so the port isn't stable (`RawReader::stable`), and both fetches take the word's
    /// readability and value from its one read, through a memo.
    ///
    /// A word is readable if the child's nested tables, in format `N`, map `gpa` write-back to a
    /// frame of the root's RAM (`root::frame_kind`). An unaligned `gpa`, which the contract
    /// excludes, isn't.
    ///
    /// It must not run inside another `shootdown::withheld`, which stops hv where uses nest: the
    /// fetch runs within the processor's handling of an exit or its entry (hv-svm's shadow step
    /// for an NMI window, before VMRUN), or DispatchVp's handling, outside the dispatch's two: its
    /// check of a spurious nested fault and its read of a fast call's input.
    ///
    /// # Safety
    ///
    /// `root` is the nested root of the child's VP that the calling CPU's dispatch runs: the root
    /// of its partition's nested tables, in the backend's format `N`, which DispatchVp's glue gives
    /// the VP's control block. The calling CPU already publishes that partition to the shootdown
    /// protocol (`shootdown::enter`): `withheld` keeps the tables of the partition that the CPU
    /// publishes, not of any `root` passed here.
    pub unsafe fn read_u64<N: Nested>(&self, root: u64, gpa: u64) -> Option<u64> {
        if gpa & 7 != 0 {
            return None;
        }
        shootdown::withheld(|| {
            // SAFETY: the walk reads only the child's nested tables, from their root, as the caller
            // guarantees, and it ends, with the load, within `withheld`, before the CPU refreshes
            // its shootdown generation (`space::direct_load`'s contract).
            let load = unsafe { space::direct_load() };
            let (pa, attrs) = lookup_in::<N, _>(&load, root, gpa).0?;
            let write_back = matches!(N::memtype_of(attrs), Some(MemType::WriteBack));
            if !write_back || frame_kind(pa / PAGE_SIZE) != Some(Kind::Ram) {
                return None;
            }
            // SAFETY: `pa` is 8-byte aligned, since a page maps `gpa` at the same offset in it. Its
            // frame is the root's RAM, which hv's direct map covers: hv-mm gives the root only the
            // memory map's RAM, which the direct map covers but for hv's image, and the image holds
            // none of the root's frames. The CPU holds back its side of the shootdown protocol, so
            // the frame stays the child's until the load ends. The child, or the root, may write
            // the word meanwhile, so it's loaded once, volatile.
            Some(unsafe { memory::virt(pa).cast::<u64>().read_volatile() })
        })
    }
}
