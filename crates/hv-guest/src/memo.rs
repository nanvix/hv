// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Guest memory that hv reads at most once per word during a call.
//!
//! Other processors may change a child's memory while hv reads it, so two reads of one word can
//! return two values, and a walk that read both would follow no memory at all. A [`Memo`] reads
//! each word once, through a [`RawReader`] that promises nothing about values, and answers every
//! later read of the word from what it read, readable or not. The walks of one call therefore all
//! see one memory, the memo's, and so does an instruction fetch through it ([`fetch`]); the
//! walker's proofs hold of it, whatever the child changes meanwhile.

use vstd::prelude::*;

use crate::bits::{bit, mask};
use crate::fetch::{CodeSegment, Fetched, MAX_INSTRUCTION_LEN, byte_linear_addr};
use crate::memory::GpaReader;
use crate::regs::{Features, Regs};
use crate::translate::{self, Mapping};
use crate::translation::{Fault, PageSize};

#[cfg(verus_only)]
use crate::fetch::spec::{fetched, walk_blocked};
#[cfg(verus_only)]
use crate::translate::proofs::{
    lemma_linear_reads_aligned, lemma_linear_reads_grow, lemma_linear_set, linear_set,
};
#[cfg(verus_only)]
use crate::translate::spec::{linear_reads, walk_matches_linear};
#[cfg(verus_only)]
use hv_hwspec::addr::PhysMem;
#[cfg(verus_only)]
use hv_hwspec::linear;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Guest memory as hv reads it, one 8-byte word at a time, with no promise about the values:
/// another processor may change a word between two reads of it. Its readability may change too,
/// for a live read that an unmap can race: then the reader isn't [`stable`](RawReader::stable), and
/// a memo takes a word's readability, like its value, from its one read.
pub trait RawReader {
    /// Whether the 8 bytes at the 8-byte-aligned guest-physical address `gpa` can be read, for a
    /// stable reader.
    spec fn readable(&self, gpa: u64) -> bool;

    /// Whether a word's readability holds still while hv reads, as under a lock that keeps the
    /// child's address space: then a read succeeds exactly where the word is readable.
    spec fn stable(&self) -> bool;

    /// Whether a read of the word at `gpa` may have returned `value`: what the reader says of the
    /// memory that it reads values from. A reader that says nothing leaves it true.
    open spec fn word(&self, gpa: u64, value: u64) -> bool {
        true
    }

    /// Reads the 8 bytes at `gpa`, which is 8-byte aligned.
    fn read(&self, gpa: u64) -> (value: Option<u64>)
        requires
            gpa & 7 == 0,
        ensures
            self.stable() ==> (value is Some <==> self.readable(gpa)),
            value matches Some(v) ==> self.word(gpa, v),
    ;
}

/// Whether each word of `memory`, by guest-physical address, holds a value that a read through
/// `raw` returned at it ([`RawReader::word`]): the memory that a walk through a memo over `raw`
/// read, rather than some memory (`proofs::lemma_read_by`).
pub open spec fn read_by<R: RawReader>(raw: &R, memory: Map<nat, nat>) -> bool {
    forall|gpa: u64| #[trigger]
        memory.contains_key(gpa as nat) ==> {
            &&& memory[gpa as nat] < 0x1_0000_0000_0000_0000
            &&& raw.word(gpa, memory[gpa as nat] as u64)
        }
}

/// The most words that a memo holds: enough for the 4 PDPTEs and the 5 entries of a walk, or for
/// the 2 walks and 3 words of an instruction fetch.
pub const MEMO_WORDS: usize = 16;

/// The words that hv has read during one call, each once. As a [`GpaReader`] it reads only these:
/// a word that it read reads as what it read, and any other word can't be read.
pub struct Memo {
    addrs: [u64; MEMO_WORDS],
    values: [u64; MEMO_WORDS],
    readable: [bool; MEMO_WORDS],
    len: usize,
}

impl Memo {
    /// A memo that holds no word.
    pub fn new() -> (m: Self)
        ensures
            m.wf(),
            m.spec_len() == 0,
            forall|gpa: u64| #[trigger] m.entry(gpa) is None,
    {
        let m = Memo {
            addrs: [0;MEMO_WORDS],
            values: [0;MEMO_WORDS],
            readable: [false;MEMO_WORDS],
            len: 0,
        };
        proof {
            assert forall|gpa: u64| #[trigger] m.entry(gpa) is None by {
                assert(m.find_from(gpa, 0) is None);
            }
        }
        m
    }

    /// The index of `gpa`'s word, if the memo holds it.
    fn find(&self, gpa: u64) -> (r: Option<usize>)
        ensures
            r matches Some(i) ==> self.find_from(gpa, 0) == Some(i as int) && i < MEMO_WORDS,
            r is None ==> self.find_from(gpa, 0) is None,
    {
        let mut i = 0;
        while i < self.len && i < MEMO_WORDS
            invariant
                i <= MEMO_WORDS,
                self.find_from(gpa, 0) == self.find_from(gpa, i as int),
            decreases MEMO_WORDS - i,
        {
            if self.addrs[i] == gpa {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// Whether the memo holds `gpa`'s word, readable or not.
    pub fn holds(&self, gpa: u64) -> (r: bool)
        ensures
            r == self.entry(gpa) is Some,
    {
        self.find(gpa).is_some()
    }

    /// Reads `gpa`'s word through `raw`, unless the memo holds it already or is full, and returns
    /// what the memo then holds for it: its value, or `None` if it can't be read.
    pub fn load<R: RawReader>(&mut self, raw: &R, gpa: u64) -> (value: Option<u64>)
        requires
            gpa & 7 == 0,
            old(self).wf(),
            old(self).agrees(raw),
        ensures
            final(self).wf(),
            final(self).agrees(raw),
            final(self).extends(&*old(self)),
            old(self).entry(gpa) is Some || old(self).spec_len() == MEMO_WORDS ==> *final(self)
                == *old(self),
            old(self).entry(gpa) is None && old(self).spec_len() < MEMO_WORDS ==> {
                &&& final(self).spec_len() == old(self).spec_len() + 1
                &&& final(self).entry(gpa) is Some
            },
            forall|g: u64| g != gpa ==> #[trigger] final(self).entry(g) == old(self).entry(g),
            value == final(self).read_spec(gpa),
    {
        if let Some(i) = self.find(gpa) {
            return if self.readable[i] {
                Some(self.values[i])
            } else {
                None
            };
        }
        if self.len >= MEMO_WORDS {
            return None;
        }
        let ghost old_memo = *self;
        let value = raw.read(gpa);
        let n = self.len;
        self.addrs[n] = gpa;
        match value {
            Some(v) => {
                self.values[n] = v;
                self.readable[n] = true;
            },
            None => {
                self.readable[n] = false;
            },
        }
        self.len = n + 1;
        proof {
            proofs::lemma_append(old_memo, *self, gpa);
            if raw.stable() {
                assert forall|g: u64| #[trigger] self.entry(g) is Some implies (self.entry(
                    g,
                )->0 is Some <==> raw.readable(g)) by {
                    if g != gpa {
                        assert(old_memo.entry(g) is Some);
                    }
                }
            }
            assert forall|g: u64| #[trigger]
                self.entry(g) matches Some(Some(v)) ==> raw.word(g, v) by {
                if g != gpa && self.entry(g) is Some {
                    assert(old_memo.entry(g) is Some);
                }
            }
            assert forall|g: u64| g != gpa implies #[trigger] self.entry(g) == old_memo.entry(
                g,
            ) by {
                if old_memo.entry(g) is Some {
                    assert(self.extends(&old_memo));
                }
            }
        }
        value
    }
}

impl GpaReader for Memo {
    open spec fn mem(&self) -> PhysMem {
        |gpa: u64|
            match self.entry(gpa) {
                Some(Some(v)) => v,
                _ => 0,
            }
    }

    open spec fn readable(&self, gpa: u64) -> bool {
        self.entry(gpa) matches Some(Some(_))
    }

    fn read_u64(&self, gpa: u64) -> (value: Option<u64>) {
        match self.find(gpa) {
            Some(i) => if self.readable[i] {
                Some(self.values[i])
            } else {
                None
            },
            None => None,
        }
    }
}

/// Translates `la` as [`translate::walk`] does, through `memo`: each word that the walk needs and
/// the memo doesn't hold yet, it reads through `raw` and walks again, until the walk reads only
/// words that the memo holds or the memo is full. The outcome is the model's for the memo's
/// memory, and where it reports a word that it couldn't read, the memo found the word unreadable,
/// unless it was full. A walk reads at most 5 words, so a memo with room for 5 more never fills.
/// Unless it reports a word that it couldn't read, the memo holds every word that the walk reads,
/// readable.
pub fn walk<R: RawReader>(
    raw: &R,
    memo: &mut Memo,
    features: &Features,
    regs: &Regs,
    la: u64,
) -> (r: Result<Mapping, Fault>)
    requires
        features.wf(),
        old(memo).wf(),
        old(memo).agrees(raw),
    ensures
        final(memo).wf(),
        final(memo).agrees(raw),
        final(memo).extends(&*old(memo)),
        walk_matches_linear(
            &*final(memo),
            r,
            linear::translate(final(memo).mem(), features@, regs@, la),
        ),
        r matches Err(Fault::Unreadable(gpa)) ==> linear_reads(
            final(memo).mem(),
            features@,
            regs@,
            la,
            gpa,
        ),
        r matches Err(Fault::Unreadable(gpa)) ==> (old(memo).spec_len() + 5 <= MEMO_WORDS ==> {
            &&& final(memo).entry(gpa) == Some(None::<u64>)
            &&& raw.stable() ==> !raw.readable(gpa)
        }),
        !(r matches Err(Fault::Unreadable(_))) ==> forall|gpa: u64| #[trigger]
            linear_reads(final(memo).mem(), features@, regs@, la, gpa) ==> final(memo).readable(
                gpa,
            ),
{
    // The words that the walks read and the memo didn't hold, which it then read.
    let ghost mut loaded = Set::<u64>::empty();
    proof {
        assert(Set::<u64>::empty().len() == 0) by {
            broadcast use vstd::set::lemma_set_empty_len;

        }
    }
    loop
        invariant
            features.wf(),
            memo.wf(),
            memo.agrees(raw),
            memo.extends(&*old(memo)),
            memo.spec_len() == old(memo).spec_len() + loaded.len(),
            forall|w: u64| #[trigger]
                loaded.contains(w) ==> memo.entry(w) is Some && linear_reads(
                    memo.mem(),
                    features@,
                    regs@,
                    la,
                    w,
                ),
        decreases MEMO_WORDS - memo.spec_len(),
    {
        let r = translate::walk(&*memo, features, regs, la);
        let gpa = match r {
            Err(Fault::Unreadable(gpa)) => gpa,
            _ => return r,
        };
        proof {
            // With room for 5 words at the start, a word that the walk reads and the memo doesn't
            // hold is one more than those it read, among at most 5: the memo still has room.
            if old(memo).spec_len() + 5 <= MEMO_WORDS && memo.entry(gpa) is None {
                let words = linear_set(memo.mem(), features@, regs@, la);
                lemma_linear_set(memo.mem(), features@, regs@, la);
                assert(loaded.insert(gpa).subset_of(words));
                vstd::set_lib::lemma_len_subset(loaded.insert(gpa), words);
                vstd::set::lemma_set_insert_len(loaded, gpa);
                lemma_linear_reads_aligned(memo.mem(), features@, regs@, la, gpa);
            }
        }
        if gpa & 7 != 0 || memo.holds(gpa) || memo.len >= MEMO_WORDS {
            return r;
        }
        let ghost before = *memo;
        memo.load(raw, gpa);
        proof {
            proofs::lemma_extends_trans(*old(memo), before, *memo);
            assert forall|a: u64| a != gpa implies #[trigger] memo.mem()(a) == before.mem()(a) by {
                assert(memo.entry(a) == before.entry(a));
            }
            assert forall|w: u64| #[trigger] loaded.insert(gpa).contains(w) implies memo.entry(
                w,
            ) is Some && linear_reads(memo.mem(), features@, regs@, la, w) by {
                lemma_linear_reads_grow(before.mem(), memo.mem(), features@, regs@, la, gpa, w);
            }
            vstd::set::lemma_set_insert_len(loaded, gpa);
            loaded = loaded.insert(gpa);
        }
    }
}

impl Default for Memo {
    fn default() -> Self {
        Self::new()
    }
}

/// Fetches up to 15 bytes of the instruction at `rip` in `cs` as [`crate::fetch::fetch`] does, but
/// through `memo`. It first loads into the memo, through `raw`, the words that the fetch reads (the
/// walks of the instruction's pages and the words that hold its bytes, each once), and then
/// fetches from the memo alone. The bytes are therefore the model's for one memory, the memo's,
/// whatever another processor changes meanwhile. A fetch reads at most 13 words, 2 walks' and 3 of
/// bytes, so a new memo holds them all; a full one would end the bytes at a word it doesn't hold.
pub fn fetch<R: RawReader>(
    raw: &R,
    memo: &mut Memo,
    features: &Features,
    regs: &Regs,
    cs: &CodeSegment,
    rip: u64,
    cpl3: bool,
) -> (r: Fetched)
    requires
        features.wf(),
        old(memo).wf(),
        old(memo).agrees(raw),
    ensures
        final(memo).wf(),
        final(memo).agrees(raw),
        final(memo).extends(&*old(memo)),
        r.len <= MAX_INSTRUCTION_LEN,
        forall|i: int|
            0 <= i < r.len ==> #[trigger] fetched(
                &*final(memo),
                features@,
                regs@,
                cs@,
                rip,
                cpl3,
                i,
            ) == Some(r.bytes@[i]),
        forall|i: int| r.len <= i < MAX_INSTRUCTION_LEN ==> r.bytes@[i] == 0,
        r.len < MAX_INSTRUCTION_LEN ==> fetched(
            &*final(memo),
            features@,
            regs@,
            cs@,
            rip,
            cpl3,
            r.len as int,
        ) is None || walk_blocked(&*final(memo), features@, regs@, cs@, rip, r.len as int),
{
    load_instruction(raw, memo, features, regs, cs, rip);
    crate::fetch::fetch(&*memo, features, regs, cs, rip, cpl3)
}

/// Loads into `memo`, through `raw`, the words that a fetch of the instruction at `rip` in `cs`
/// reads: for each of its bytes in turn, the walk of the byte's page, once per page, and the word
/// that holds the byte, until a byte whose address or walk fails. It loads a byte's word whether or
/// not the fetch may execute it; the fetch checks that.
fn load_instruction<R: RawReader>(
    raw: &R,
    memo: &mut Memo,
    features: &Features,
    regs: &Regs,
    cs: &CodeSegment,
    rip: u64,
)
    requires
        features.wf(),
        old(memo).wf(),
        old(memo).agrees(raw),
    ensures
        final(memo).wf(),
        final(memo).agrees(raw),
        final(memo).extends(&*old(memo)),
{
    let paging = bit(regs.cr0, 31);
    let mut walked: Option<(u64, u64, PageSize)> = None;
    let mut i: usize = 0;
    while i < MAX_INSTRUCTION_LEN
        invariant
            features.wf(),
            memo.wf(),
            memo.agrees(raw),
            memo.extends(&*old(memo)),
        decreases MAX_INSTRUCTION_LEN - i,
    {
        let la = match byte_linear_addr(regs, cs, rip, i as u64) {
            Some(la) => la,
            None => return,
        };
        let gpa = if !paging {
            la & mask(31, 0)
        } else {
            let hit = match walked {
                Some((page, frame, size)) => if page == la >> 12 {
                    Some((frame, size))
                } else {
                    None
                },
                None => None,
            };
            let (frame, size) = match hit {
                Some(hit) => hit,
                None => {
                    let ghost before = *memo;
                    let r = walk(raw, memo, features, regs, la);
                    proof {
                        proofs::lemma_extends_trans(*old(memo), before, *memo);
                    }
                    match r {
                        Ok(Mapping::Paged(t)) => {
                            walked = Some((la >> 12, t.page, t.size));
                            (t.page, t.size)
                        },
                        _ => return,
                    }
                },
            };
            frame | (la & mask(size.shift() - 1, 0))
        };
        let ghost before = *memo;
        let word = gpa & !7u64;
        assert(word & 7 == 0) by (bit_vector)
            requires
                word == gpa & !7u64,
        ;
        if memo.load(raw, word).is_none() {
            proof {
                proofs::lemma_extends_trans(*old(memo), before, *memo);
            }
            return;
        }
        proof {
            proofs::lemma_extends_trans(*old(memo), before, *memo);
        }
        i += 1;
    }
}

} // verus!
