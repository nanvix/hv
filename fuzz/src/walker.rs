// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `walker` target: hv-guest's translation and instruction fetch, compared with the reference
//! model of its differential tests (crates/hv-guest/tests/reference), on guests built from the
//! fuzzer's input. The guest's memory is the input's first 64 words, repeated through the
//! guest-physical address space, so the fuzzer writes the paging-structure entries itself. The rest
//! of the input drives the differential tests' scenario generator, then picks the PDPTE registers,
//! where readable memory ends, and how the words repeat: all 64 every 512 bytes, or 8 per frame
//! every 64 bytes, by the frame's number modulo 8, so that a walk or a fetch that reads the wrong
//! frame reads other values. Verus proves the walker against hv-hwspec's models; this checks both
//! the models and the code against an independent reading of the SDM.

// Shared with the differential tests, which use all of it.
#[allow(dead_code)]
#[path = "../../crates/hv-guest/tests/reference/mod.rs"]
mod reference;

use hv_guest::fetch::fetch;
use hv_guest::memory::GpaReader;
use hv_guest::translate::translate;
use reference::scenario::{Source, scenario};
use reference::{Guest, outcome};

#[cfg(test)]
mod tests;

/// The number of 8-byte words of guest memory.
const WORDS: usize = 64;

/// The bytes of `data`, 8 at a time as little-endian values, then zeros.
struct Input<'a>(&'a [u8]);

impl Source for Input<'_> {
    fn next(&mut self) -> u64 {
        let (head, rest) = self.0.split_at(self.0.len().min(8));
        self.0 = rest;
        let mut bytes = [0; 8];
        bytes[..head.len()].copy_from_slice(head);
        u64::from_le_bytes(bytes)
    }
}

/// Guest memory: `words`, repeated through the guest-physical address space, and unreadable from
/// `end` on. Unless `paged`, all of them repeat every 512 bytes; if `paged`, the frames whose
/// numbers are equal modulo 8 repeat their own 8 words every 64 bytes.
struct Memory {
    words: [u64; WORDS],
    paged: bool,
    end: u64,
}

impl Memory {
    fn word(&self, gpa: u64) -> Option<u64> {
        let index = if self.paged {
            (gpa >> 12) % 8 * 8 + gpa / 8 % 8
        } else {
            gpa / 8 % WORDS as u64
        };
        (gpa < self.end).then(|| self.words[index as usize])
    }
}

impl GpaReader for Memory {
    fn read_u64(&self, gpa: u64) -> Option<u64> {
        self.word(gpa)
    }
}

/// Builds a guest from `data`, and checks that hv-guest translates its scenario's address and
/// fetches at its RIP as the reference model does.
pub fn run(data: &[u8]) {
    let (words, rest) = data.split_at(data.len().min(8 * WORDS));
    let mut words = Input(words);
    let words = core::array::from_fn(|_| words.next());
    let mut src = Input(rest);
    let mut s = scenario(&mut src);
    s.regs.pdptes = core::array::from_fn(|_| src.next());
    let end = !src.next();
    let paged = src.next() & 1 != 0;
    let mem = Memory { words, paged, end };
    let read = |gpa| mem.word(gpa);
    let guest = Guest {
        read: &read,
        features: s.features,
        regs: s.regs,
    };
    let translated = outcome(translate(&mem, &s.features, &s.regs, s.la, &s.access));
    assert_eq!(translated, guest.translate(s.la, s.access), "{s:?}");
    let fetched = fetch(&mem, &s.features, &s.regs, &s.cs, s.rip, s.cpl3);
    let expected = guest.fetch(&s.cs, s.rip, s.cpl3);
    assert_eq!(&fetched.bytes[..fetched.len], &expected[..], "{s:?}");
    assert!(fetched.bytes[fetched.len..].iter().all(|&b| b == 0));
}
