// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's memory for hv-svm's instruction fetch, which hv's SVM wiring hands it as its port
//! (`hv_svm::fetch::Port`), for the root's exits that the SVM backend completes: the words of the
//! root's RAM that its identity NPT maps, read through hv's direct map. Under either backend, the
//! same reads, but only through write-back leaves, are hv-vp's instruction fetch's memory
//! (`RootMemory`), for the root's accesses to hv-ctl's device (`hvctl::serve`).
//!
//! Each read walks the root's NPT without a lock (`tables_load`, hv-ept's `lookup_in`), and loads
//! the word while the CPU holds back its side of the shootdown protocol (`shootdown::withheld`),
//! so a frame that the walk finds stays the root's until the load ends: a deposit hides the frame
//! from the NPT, and hands it on only once every CPU that publishes the root has acked, which a
//! CPU that holds back hasn't. A read after a deposit has hidden the frame finds no page, which
//! stops the fetch. Each word that the port refuses comes with why (`Unread`), which hv logs where
//! the root's exit that needed it is unsupported (`svm::Wiring`).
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
//! programming, §7.6.2 leaves the L2 and L3 caches' behavior model-dependent, whatever made an
//! access CD. hv's own CR0.CD stays clear under SVM (`RootBackend::COPIES_CACHE_DISABLE`). The
//! fetch then decodes an older instruction, which hv completes on the root's own state, as when
//! the root rewrites an instruction between its exit and the fetch, or refuses where it doesn't
//! match the exit, which stops the root.

use core::cell::RefCell;
use core::fmt;
use core::marker::PhantomData;

use hv_abi::boot::PAGE_SIZE;
use hv_ept::child::lookup_in;
use hv_ept::mtrr::Kind;
use hv_guest::memo::MEMO_WORDS;
use hv_guest::memory::GpaReader;
use hv_paging::nested::{MemType, Nested};
use hv_paging::npt::Npt;
use hv_svm::fetch::readable_type;

use super::{frame_kind, tables_load, tables_root};
use crate::{memory, shootdown};

/// The root's memory, for hv-svm's instruction fetch: its RAM, as its identity NPT maps it.
pub struct RootPort;

/// Why the root's fetch port refuses a word (`RootPort::read`), which hv logs where the root's
/// exit that needed it is unsupported.
#[derive(Clone, Copy, Debug)]
pub enum Unread {
    /// The address isn't 8-byte aligned.
    Unaligned,
    /// The nested root isn't the root's identity tables'.
    OtherRoot,
    /// The root's identity tables map no page there.
    Unmapped,
    /// The leaf's memory type, which the port doesn't read under (`readable_type`).
    Type(Option<MemType>),
    /// What the page's frame is (`frame_kind`): not the root's RAM.
    Frame(Option<Kind>),
}

impl fmt::Display for Unread {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Unread::Unaligned => f.write_str("it isn't 8-byte aligned"),
            Unread::OtherRoot => f.write_str("the nested root isn't the root's NPT"),
            Unread::Unmapped => f.write_str("the root's NPT maps no page there"),
            Unread::Type(Some(t)) => write!(f, "its NPT leaf's memory type is {t:?}"),
            Unread::Type(None) => f.write_str("its NPT leaf has no memory type"),
            Unread::Frame(Some(k)) => write!(f, "its frame is {k:?}, not RAM"),
            Unread::Frame(None) => f.write_str("its frame is none that the root reaches"),
        }
    }
}

impl RootPort {
    /// The root table of the root's identity tables, the nested root at which the port reads
    /// (`tables_root`), once hv has built them.
    pub fn nested_root() -> Option<u64> {
        tables_root()
    }

    /// The 8 bytes at the guest-physical address `gpa` of the partition whose nested root is
    /// `root`, with `hv_svm::fetch::Port::read_u64`'s contract, but for an `Err` in place of
    /// `None`, which says why: `gpa` is 8-byte aligned; the result is `Ok` if and only if the word
    /// is readable, and then it's the word that the partition's memory holds at `gpa`, read once.
    ///
    /// A word is readable if `root` is the root table of the root's identity tables
    /// (`tables_root`), and they map `gpa` to a frame of the root's RAM (`frame_kind`) with a type
    /// that `readable_type` accepts, any but write-combining. An unaligned `gpa`, which the
    /// contract excludes, isn't.
    ///
    /// It must not run inside another `shootdown::withheld`, which stops hv where uses nest.
    pub fn read(&self, root: u64, gpa: u64) -> Result<u64, Unread> {
        read_in::<Npt>(root, gpa, readable_type)
    }
}

/// The root's memory for hv-vp's instruction fetch (`hv_vp::child::fetch::fetch`), which hv-ctl's
/// glue hands it as its `GpaReader` (`hvctl::serve`), under either backend: the words of the
/// root's RAM that its identity tables, in format `N`, the backend's (`RootBackend::Nested`), map
/// write-back, read through hv's direct map.
///
/// It reads as `RootPort::read` does, at the root table of the root's identity tables
/// (`tables_root`), but only where the leaf's type is write-back, as a child's fetch port does
/// (`world::fetch`): hv's write-back read is then coherent with the root's own accesses, with no
/// reading of the memory types' combinations, under EPT as under the NPT. A word under any other
/// type, as every leaf is while the root's MTRRs are off, isn't readable: the fetch stops there.
/// Like `read`, it must not run inside another `shootdown::withheld`.
///
/// It reads each word once, and answers every later read of the word, readable or not, from that
/// read, as hv-guest's memo does (`hv_guest::memo::Memo`): the fetch's proofs take repeated reads
/// of a word to agree (`GpaReader::mem`), which the root's other vCPUs, or a deposit, could break
/// between two live reads, mixing an instruction from two moments. So it serves one fetch only:
/// hv makes one for each (`hvctl::serve`). Past `MEMO_WORDS` words, more than a fetch reads (two
/// walks of 5 words and 3 words of bytes), it reads no more, and any word that it hasn't read
/// isn't readable.
pub struct RootMemory<N> {
    words: RefCell<Words>,
    format: PhantomData<fn() -> N>,
}

/// The words that a `RootMemory` has read, each with what its read returned.
struct Words {
    gpas: [u64; MEMO_WORDS],
    values: [Option<u64>; MEMO_WORDS],
    len: usize,
}

impl<N> Default for RootMemory<N> {
    fn default() -> Self {
        Self {
            words: RefCell::new(Words {
                gpas: [0; MEMO_WORDS],
                values: [None; MEMO_WORDS],
                len: 0,
            }),
            format: PhantomData,
        }
    }
}

impl<N: Nested> GpaReader for RootMemory<N> {
    fn read_u64(&self, gpa: u64) -> Option<u64> {
        let mut words = self.words.borrow_mut();
        let len = words.len;
        if let Some(i) = words.gpas[..len].iter().position(|&g| g == gpa) {
            return words.values[i];
        }
        if len == MEMO_WORDS {
            return None;
        }
        let value = tables_root()
            .and_then(|root| read_in::<N>(root, gpa, |t| t == Some(MemType::WriteBack)).ok());
        words.gpas[len] = gpa;
        words.values[len] = value;
        words.len = len + 1;
        value
    }
}

/// The 8 bytes at `gpa` of the root's memory, through its identity tables in format `N`, whose
/// root table is `root`, as `RootPort::read` reads them, where `readable` accepts the leaf's
/// memory type.
fn read_in<N: Nested>(
    root: u64,
    gpa: u64,
    readable: fn(Option<MemType>) -> bool,
) -> Result<u64, Unread> {
    if gpa & 7 != 0 {
        return Err(Unread::Unaligned);
    }
    if tables_root() != Some(root) {
        return Err(Unread::OtherRoot);
    }
    shootdown::withheld(|| {
        // SAFETY: the walk starts at the root table that `tables_root` gives, and the frame
        // that it finds is read in the same `withheld` (`tables_load`'s contract).
        let loads = unsafe { tables_load() };
        let (pa, attrs) = lookup_in::<N, _>(&loads, root, gpa).ok_or(Unread::Unmapped)?;
        let memtype = N::memtype_of(attrs);
        if !readable(memtype) {
            return Err(Unread::Type(memtype));
        }
        let kind = frame_kind(pa / PAGE_SIZE);
        if kind != Some(Kind::Ram) {
            return Err(Unread::Frame(kind));
        }
        // SAFETY: `pa` is 8-byte aligned, since a page maps `gpa` at the same offset in it. Its
        // frame is the root's RAM, which hv's direct map covers: hv-mm gives the root only the
        // memory map's RAM, which the direct map covers but for hv's image, and the image holds
        // none of the root's frames. The CPU holds back its side of the shootdown protocol, so
        // the frame stays the root's until the load ends. The root may write the word
        // meanwhile, so it's loaded once, volatile.
        Ok(unsafe { memory::virt(pa).cast::<u64>().read_volatile() })
    })
}
