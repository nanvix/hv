// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Exercises the verified allocator and reports what it did.

use core::fmt::Write;

use verus_spike_bitmap::bitmap::FrameBitmap;

const FRAMES: usize = 1000;
const TARGET: &str = if cfg!(target_os = "uefi") {
    "x86_64-unknown-uefi"
} else {
    "x86_64-unknown-none"
};

/// Allocates three frames, frees the middle one, and allocates again. Returns whether the
/// allocator behaved as its contracts promise.
pub fn run(out: &mut impl Write) -> bool {
    let mut bitmap = FrameBitmap::new(FRAMES);
    let first = [bitmap.alloc(), bitmap.alloc(), bitmap.alloc()];
    bitmap.free(1);
    let again = bitmap.alloc();
    let free = bitmap.free_count();
    let passed = first == [Some(0), Some(1), Some(2)] && again == Some(1) && free == FRAMES - 3;
    let verdict = if passed { "PASS" } else { "FAIL" };
    let _ = writeln!(
        out,
        "verus-spike-probe ({TARGET}): allocated {first:?}, freed 1, reallocated {again:?}, \
         {free} of {FRAMES} frames free: {verdict}"
    );
    passed
}
