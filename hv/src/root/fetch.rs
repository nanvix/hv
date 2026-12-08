// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's memory for hv-svm's instruction fetch, which hv's SVM wiring hands it as its port
//! (`hv_svm::fetch::Port`), for the root's exits that the SVM backend completes: the words of the
//! root's RAM that its identity NPT maps, read through hv's direct map.
//!
//! Each read walks the root's NPT without a lock (`tables_load`, hv-ept's `lookup_in`), and loads
//! the word while the CPU holds back its side of the shootdown protocol (`shootdown::withheld`),
//! so a frame that the walk finds stays the root's until the load ends: a deposit hides the frame
//! from the NPT, and hands it on only once every CPU that publishes the root has acked, which a
//! CPU that holds back hasn't. A read after a deposit has hidden the frame finds no page, which
//! stops the fetch.
//!
//! It reads only the root's RAM: never MMIO, whose reads may have side effects, nor firmware
//! memory, which hv's direct map doesn't cover. Outside RAM, the root runs no code: it gets no UEFI
//! runtime services (docs/architecture/boot.md). It reads the RAM under every type of the NPT's but
//! write-combining (hv-svm's `fetch::readable_type`), uncacheable included, the type of every leaf
//! while the root's MTRRs are off, as Linux has them on each CPU while it programs them. hv's
//! direct map holds that RAM write-back anyway, and its read stays coherent with the root's
//! accesses. Where the MTRRs, which hv leaves as firmware set them, make the memory cacheable, the
//! root's accesses through an uncacheable leaf are CD, which write back any copy newer than memory
//! and invalidate it, in any cache, before they reach memory (APM Vol. 2 §7.4, Tables 15-19 and
//! 15-20); where they make it uncacheable, hv's read is too. hv's read writes nothing, so it
//! changes no line's bytes. hv may read bytes older than the root's last write in two cases: a page
//! that the root itself maps WC stays WC under an uncacheable leaf, and WC doesn't probe the
//! caches; and while the root runs with CR0.CD set, as Linux does throughout its MTRRs'
//! programming, or hv does, since its run loop takes the root's CR0.CD after the root's CR0
//! accesses that exit to it, §7.6.2 leaves the L2 and L3 caches' behavior model-dependent, whatever
//! made an access CD. The fetch then decodes an older instruction, which hv completes on the root's
//! own state, as when the root rewrites an instruction between its exit and the fetch, or refuses
//! where it doesn't match the exit, which stops the root.

use hv_abi::boot::PAGE_SIZE;
use hv_ept::child::lookup_in;
use hv_ept::mtrr::Kind;
use hv_paging::nested::Nested;
use hv_paging::npt::Npt;
use hv_svm::fetch::readable_type;

use super::{frame_kind, tables_load, tables_root};
use crate::{memory, shootdown};

/// The root's memory, for hv-svm's instruction fetch: its RAM, as its identity NPT maps it.
pub struct RootPort;

impl RootPort {
    /// The 8 bytes at the guest-physical address `gpa` of the partition whose nested root is
    /// `root`, with `hv_svm::fetch::Port::read_u64`'s contract: `gpa` is 8-byte aligned; the
    /// result is `Some` if and only if the word is readable, and then it's the word that the
    /// partition's memory holds at `gpa`, read once.
    ///
    /// A word is readable if `root` is the root table of the root's identity tables
    /// (`tables_root`), and they map `gpa` to a frame of the root's RAM (`frame_kind`) with a type
    /// that `readable_type` accepts, any but write-combining. An unaligned `gpa`, which the
    /// contract excludes, isn't.
    ///
    /// It must not run inside another `shootdown::withheld`, which stops hv where uses nest.
    pub fn read_u64(&self, root: u64, gpa: u64) -> Option<u64> {
        if gpa & 7 != 0 || tables_root() != Some(root) {
            return None;
        }
        shootdown::withheld(|| {
            // SAFETY: the walk starts at the root table that `tables_root` gives, and the frame
            // that it finds is read in the same `withheld` (`tables_load`'s contract).
            let loads = unsafe { tables_load() };
            let (pa, attrs) = lookup_in::<Npt, _>(&loads, root, gpa)?;
            if !readable_type(Npt::memtype_of(attrs))
                || frame_kind(pa / PAGE_SIZE) != Some(Kind::Ram)
            {
                return None;
            }
            // SAFETY: `pa` is 8-byte aligned, since a page maps `gpa` at the same offset in it. Its
            // frame is the root's RAM, which hv's direct map covers: hv-mm gives the root only the
            // memory map's RAM, which the direct map covers but for hv's image, and the image holds
            // none of the root's frames. The CPU holds back its side of the shootdown protocol, so
            // the frame stays the root's until the load ends. The root may write the word
            // meanwhile, so it's loaded once, volatile.
            Some(unsafe { memory::virt(pa).cast::<u64>().read_volatile() })
        })
    }
}
