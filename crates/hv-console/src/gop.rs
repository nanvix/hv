// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An output-only text console on a linear framebuffer of 32-bit pixels.
//!
//! The console draws the 8x8 glyphs of [`font`] at twice their size, so each character cell is 16
//! pixels square, in one color on a background, black until [`Gop::restart`] changes it. Text
//! wraps at the right edge, and a line feed on the bottom row scrolls the screen up by a row.
//!
//! The console keeps the text in its own memory and never loads from the framebuffer
//! (`gop/pixels.rs`): to scroll, it moves the text, and draws only the characters that changed.

mod font;
mod pixels;
#[cfg(test)]
mod tests;

use pixels::Pixels;
use vstd::prelude::*;

verus! {

/// How many times bigger than the font's glyphs the console draws them.
const SCALE: usize = 2;

/// The side of a character cell, in pixels: a glyph's 8, [`SCALE`] times as big.
const CELL: usize = 16;

/// The most cells that the console uses, which is enough for the 240 by 135 of a 3840x2160 screen.
/// On a bigger one, it uses the rows that fit, from the top.
const CELLS: usize = 0x8000;

/// A text console on a framebuffer.
pub struct Gop {
    pixels: Pixels,
    /// The number of pixels on the screen, padding included: `stride * height`.
    size: usize,
    /// The distance between scan lines, in pixels.
    stride: usize,
    /// The size of the text grid, in cells, or 0 by 0 without a screen.
    columns: usize,
    rows: usize,
    /// The character that each cell of the grid shows, row by row.
    cells: [u8; CELLS],
    /// The cell that the next character goes to; `column` reaches `columns` at the end of a full
    /// line, which wraps before the next character.
    column: usize,
    row: usize,
    /// The pixel value of the text.
    color: u32,
    /// The pixel value of everything else.
    background: u32,
}

#[verifier::external]
impl Gop {
    /// A console without a screen, which draws nothing until [`Self::start`] gives it one.
    pub const fn off() -> Self {
        Self {
            // SAFETY: there are no pixels.
            pixels: unsafe { Pixels::new(core::ptr::null_mut(), 0) },
            size: 0,
            stride: 0,
            columns: 0,
            rows: 0,
            cells: [0;CELLS],
            column: 0,
            row: 0,
            color: 0,
            background: 0,
        }
    }

    /// Starts the console on the framebuffer at `base`, which is `size` bytes long and holds
    /// `height` scan lines of `width` visible pixels that start `stride` pixels apart. The console
    /// clears the screen and draws text in the pixel value `color`. Returns false, and changes
    /// nothing, if the framebuffer has no room for a character cell, if its scan lines don't fit in
    /// `size` bytes, or if one row has more cells than the console has room for.
    ///
    /// # Safety
    ///
    /// `base` is 4-byte aligned and points to `size` bytes of framebuffer memory that stay mapped
    /// and writable, and that only the console accesses while it draws on them. Its owner may hand
    /// the screen to someone else, as hv hands it to the root's kernel: the console then draws
    /// nothing until [`Self::restart`] takes the screen back. From then on, as at hv's panic, the
    /// other user may still write the framebuffer too, or have changed its mode, or moved it. That
    /// may garble the picture, or send the stores to another device. But `base` stays outside RAM,
    /// where no reference covers it, and the console never reads it.
    pub unsafe fn start(
        &mut self,
        base: *mut u32,
        size: usize,
        width: usize,
        height: usize,
        stride: usize,
        color: u32,
    ) -> bool {
        let Some(pixels) = stride.checked_mul(height) else {
            return false;
        };
        if width < CELL || height < CELL || width > stride || pixels > size / 4 {
            return false;
        }
        let columns = width / CELL;
        let (high, fit) = (height / CELL, CELLS / columns);
        let rows = if high < fit {
            high
        } else {
            fit
        };
        if rows == 0 {
            return false;
        }
        self.size = pixels;
        self.stride = stride;
        self.columns = columns;
        self.rows = rows;
        self.color = color;
        self.row = 0;
        self.column = 0;
        // SAFETY: the caller guarantees that the console owns the `size` bytes at `base`, which hold
        // the `pixels` pixels.
        self.pixels = unsafe { Pixels::new(base, pixels) };
        self.clear(0);
        true
    }

    /// Whether the console has a screen.
    pub fn is_on(&self) -> bool {
        self.rows > 0
    }

    /// Clears the whole screen to the pixel value `background`, which the text is drawn on from
    /// now on, and starts over at the top left: the panic screen. It also takes the screen back
    /// after the console's owner handed it over (see [`Self::start`]): it repaints every pixel, over
    /// whatever the other user drew. If that user still draws, its pixels may show over the
    /// console's.
    pub fn restart(&mut self, background: u32) {
        self.clear(background);
    }

    /// Writes `bytes` as text. A line feed starts a new line, and every other byte that isn't
    /// printable ASCII shows as `?`.
    pub fn write(&mut self, bytes: &[u8]) {
        if self.rows == 0 {
            return;
        }
        let mut i = 0;
        while i < bytes.len() {
            self.put(bytes[i]);
            i += 1;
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
        let mut i = 0;
        while i < bytes.len() && self.column < self.columns && bytes[i] != b'\n' {
            self.put(bytes[i]);
            i += 1;
        }
    }

    /// Clears the whole screen to `background`, and starts over at the top left.
    fn clear(&mut self, background: u32) {
        self.background = background;
        self.row = 0;
        self.column = 0;
        let mut cell = 0;
        while cell < CELLS {
            self.cells[cell] = b' ';
            cell += 1;
        }
        let mut at = 0;
        while at < self.size {
            self.pixels.store(at, background);
            at += 1;
        }
    }

    /// Writes `byte`.
    fn put(&mut self, byte: u8) {
        if byte == b'\n' {
            self.new_line();
            return;
        }
        if self.column == self.columns {
            self.new_line();
        }
        let (row, column) = (self.row, self.column);
        self.set(row, column, byte);
        self.column += 1;
    }

    /// Starts the next row, for which the screen scrolls up by a row if there's none.
    fn new_line(&mut self) {
        self.column = 0;
        if self.row + 1 < self.rows {
            self.row += 1;
        } else {
            self.scroll();
        }
    }

    /// Moves every row up by one and clears the bottom row. It draws only the cells whose character
    /// changes.
    fn scroll(&mut self) {
        let mut row = 0;
        while row < self.rows {
            let start = row * self.columns;
            let mut column = 0;
            while column < self.columns {
                let byte = if row + 1 < self.rows {
                    self.cells[start + self.columns + column]
                } else {
                    b' '
                };
                self.set(row, column, byte);
                column += 1;
            }
            row += 1;
        }
    }

    /// Puts the character `byte` in the cell at `row` and `column`, and draws it unless the cell
    /// shows it already.
    fn set(&mut self, row: usize, column: usize, byte: u8) {
        let cell = row * self.columns + column;
        if self.cells[cell] != byte {
            self.cells[cell] = byte;
            self.draw(row, column, byte);
        }
    }

    /// Draws the character `byte` in the cell at `row` and `column`, which holds it.
    fn draw(&mut self, row: usize, column: usize, byte: u8) {
        let glyph = font::glyph(byte);
        let mut y = 0;
        while y < CELL {
            let bits = glyph[y / SCALE];
            let line = (row * CELL + y) * self.stride + column * CELL;
            let mut x = 0;
            while x < CELL {
                let lit = (bits >> ((x / SCALE) as u8)) & 1 != 0;
                let pixel = if lit {
                    self.color
                } else {
                    self.background
                };
                self.pixels.store(line + x, pixel);
                x += 1;
            }
            y += 1;
        }
    }
}

} // verus!
