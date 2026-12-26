// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The framebuffer's pixels, as a device that hv only stores to.
//!
//! [`Pixels`] can't load a pixel. On a real machine, no cache serves a load from the framebuffer, so
//! it waits for the device's answer, about a microsecond, and for a timeout if the device doesn't
//! answer. A store waits for neither (#3190).

use vstd::prelude::*;

verus! {

/// The pixels of a framebuffer, 32 bits each.
#[verifier::external_body]
pub struct Pixels {
    /// The first pixel.
    base: *mut u32,
    /// How many pixels there are.
    count: usize,
}

impl View for Pixels {
    type V = Seq<u32>;

    /// The value that hv last stored in each pixel, or any value where it hasn't stored one. Nothing
    /// checks that the framebuffer still holds it: another user of the screen may have drawn on it.
    uninterp spec fn view(&self) -> Seq<u32>;
}

impl Pixels {
    /// The `count` pixels from `base` on.
    ///
    /// # Safety
    ///
    /// Unless `count` is 0, `base` is 4-byte aligned, and the `count` pixels are memory that stays
    /// mapped and writable, and that no reference covers as long as this may store to it: a
    /// framebuffer outside RAM, or a test's buffer.
    #[verifier::external_body]
    pub const unsafe fn new(base: *mut u32, count: usize) -> (pixels: Self)
        ensures
            pixels@.len() == count,
    {
        Self { base, count }
    }

    /// Stores `pixel` at offset `at`, and nothing past the last pixel, whatever `at` is.
    #[verifier::external_body]
    pub fn store(&mut self, at: usize, pixel: u32)
        requires
            at < old(self)@.len(),
        ensures
            final(self)@ == old(self)@.update(at as int, pixel),
    {
        if at < self.count {
            // SAFETY: `at` is within the `count` pixels, which `new`'s caller vouched for.
            unsafe { self.base.add(at).write_volatile(pixel) };
        }
    }
}

} // verus!
