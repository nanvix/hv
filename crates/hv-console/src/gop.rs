// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An output-only text console on a linear framebuffer of 32-bit pixels.
//!
//! The console draws the 8x8 glyphs of [`font`] at twice their size, so each character cell is 16
//! pixels square, in one color on a background, black until [`Gop::restart`] changes it. Text
//! wraps at the right edge, and a line feed on the bottom row scrolls the screen up by a row. The
//! console reads the framebuffer only to scroll, and every access to it is volatile, since it's
//! device memory.

mod font;
#[cfg(test)]
mod tests;

use vstd::prelude::*;

/// How many times bigger than the font's glyphs the console draws them.
const SCALE: usize = 2;
/// The side of a character cell, in pixels.
const CELL: usize = 8 * SCALE;

/// A text console on a framebuffer.
pub struct Gop {
    /// The framebuffer's first pixel.
    base: *mut u32,
    /// The number of pixels on the screen, padding included: `stride * height`.
    pixels: usize,
    /// The distance between scan lines, in pixels.
    stride: usize,
    /// The size of the text grid, in cells.
    columns: usize,
    rows: usize,
    /// The cell that the next character goes to; `column` reaches `columns` at the end of a full
    /// line, which wraps before the next character.
    column: usize,
    row: usize,
    /// The pixel value of the text.
    color: u32,
    /// The pixel value of everything else.
    background: u32,
}

verus! {

#[verifier::external]
impl Gop {
    /// A console on the framebuffer at `base`, which is `size` bytes long and holds `height` scan
    /// lines of `width` visible pixels that start `stride` pixels apart. The console clears the
    /// screen and draws text in the pixel value `color`. It's `None` if the framebuffer has no
    /// room for a character cell, or if its scan lines don't fit in `size` bytes.
    ///
    /// # Safety
    ///
    /// `base` is 4-byte aligned and points to `size` bytes of framebuffer memory that stay mapped
    /// and writable, and that only the console accesses while it draws on them. Its owner may hand
    /// the screen to someone else, as hv hands it to the root's kernel: the console then draws
    /// nothing until [`Self::restart`] takes the screen back, and that other user must have kept
    /// the framebuffer's mode. From then on, as at hv's panic, the other user may still write the
    /// framebuffer too, which only garbles the picture: it's device memory outside RAM, which no
    /// reference covers, and the console only reads it back to scroll.
    pub unsafe fn new(
        base: *mut u32,
        size: usize,
        width: usize,
        height: usize,
        stride: usize,
        color: u32,
    ) -> Option<Self> {
        let pixels = stride.checked_mul(height)?;
        if width < CELL || height < CELL || width > stride || pixels > size / 4 {
            return None;
        }
        for offset in 0..pixels {
            // SAFETY: the caller guarantees that the console owns the `size` bytes at `base`,
            // which hold the `pixels` pixels.
            unsafe { base.add(offset).write_volatile(0) };
        }
        Some(
            Self {
                base,
                pixels,
                stride,
                columns: width / CELL,
                rows: height / CELL,
                column: 0,
                row: 0,
                color,
                background: 0,
            },
        )
    }

    /// Clears the whole screen to the pixel value `background`, which the text is drawn on from
    /// now on, and starts over at the top left: the panic screen. It also takes the screen back
    /// after the console's owner handed it over (see [`Self::new`]): it repaints every pixel, over
    /// whatever the other user drew. If that user still draws, its pixels may show over the
    /// console's.
    pub fn restart(&mut self, background: u32) {
        for offset in 0..self.pixels {
            // SAFETY: the screen's `stride * height` pixels lie within the framebuffer, which `new`
            // checked, and the console's owner draws again only from here, once it has taken the
            // screen back; another user that may still write it can only garble the picture
            // (`new`).
            unsafe { self.base.add(offset).write_volatile(background) };
        }
        self.background = background;
        self.column = 0;
        self.row = 0;
    }

    /// Writes `bytes` as text. A line feed starts a new line, and every other byte that isn't
    /// printable ASCII shows as `?`.
    pub fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            if byte == b'\n' {
                self.new_line();
            } else {
                if self.column == self.columns {
                    self.new_line();
                }
                self.draw(font::glyph(byte));
                self.column += 1;
            }
        }
    }

    /// Whether the next byte starts a line: the console hasn't drawn a character since it started,
    /// restarted, or wrote a line feed with [`write`](Self::write). A full row doesn't end its
    /// line, which goes on on the next row.
    pub fn ends_line(&self) -> bool {
        self.column == 0
    }

    /// Writes `bytes` as text on the current row, as [`write`](Self::write) does, but drops what
    /// doesn't fit on the row instead of wrapping it, so it scrolls nothing away. A line feed ends
    /// the text.
    pub fn write_clipped(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            if byte == b'\n' || self.column == self.columns {
                return;
            }
            self.draw(font::glyph(byte));
            self.column += 1;
        }
    }

    fn new_line(&mut self) {
        self.column = 0;
        if self.row + 1 < self.rows {
            self.row += 1;
        } else {
            self.scroll();
        }
    }

    /// Moves every text row up by one and clears the bottom row. The copy runs forward, so it
    /// reads each pixel before it overwrites it.
    fn scroll(&mut self) {
        let row = CELL * self.stride;
        let kept = (self.rows - 1) * row;
        for offset in 0..kept {
            // SAFETY: the text rows lie within the framebuffer's `stride * height` pixels, because
            // `rows * CELL <= height`, and only the console accesses them while it draws (`new`).
            unsafe {
                let pixel = self.base.add(offset + row).read_volatile();
                self.base.add(offset).write_volatile(pixel);
            }
        }
        for offset in kept..kept + row {
            // SAFETY: the bottom text row lies within the framebuffer's pixels, as above.
            unsafe { self.base.add(offset).write_volatile(self.background) };
        }
    }

    /// Draws `glyph` in the current cell, which is on the screen.
    fn draw(&mut self, glyph: [u8; 8]) {
        let cell = self.row * CELL * self.stride + self.column * CELL;
        for y in 0..CELL {
            let bits = glyph[y / SCALE];
            for x in 0..CELL {
                let lit = (bits >> (x / SCALE)) & 1 != 0;
                let pixel = if lit {
                    self.color
                } else {
                    self.background
                };
                // SAFETY: the cell lies within the framebuffer's `stride * height` pixels, because
                // `rows * CELL <= height` and `columns * CELL <= width <= stride`, and only the
                // console accesses it while it draws (`new`).
                unsafe { self.base.add(cell + y * self.stride + x).write_volatile(pixel) };
            }
        }
    }
}

} // verus!
