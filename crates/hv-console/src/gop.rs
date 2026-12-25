// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An output-only text console on a linear framebuffer of 32-bit pixels.
//!
//! The console draws the 8x8 glyphs of [`font`] at twice their size, so each character cell is 16
//! pixels square, in one color on a background, black until [`Gop::restart`] changes it. Text
//! wraps at the right edge, and a line feed on the bottom row scrolls the screen up by a row.
//!
//! The console keeps the text in its own memory and never loads from the framebuffer
//! (`gop/pixels.rs`): to scroll, it moves the text, and draws only the characters that changed. Verus
//! proves that every store goes to a pixel of the screen, within the framebuffer's bytes, and that the
//! stores make the framebuffer show the text, pixel by pixel, unless another user of the screen draws
//! on it too.

mod font;
mod pixels;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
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

impl Gop {
    /// A console without a screen, which draws nothing until [`Self::start`] gives it one.
    pub const fn off() -> (gop: Self)
        ensures
            gop.wf(),
            !gop.spec_is_on(),
    {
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
    ) -> (on: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            on == spec::has_room(size as int, width as int, height as int, stride as int),
            on ==> final(self).spec_is_on() && final(self).spec_pixels() == stride * height,
            on ==> final(self)@ == spec::screen(width as int, height as int),
            on ==> final(self).spec_format() == (stride, color) && final(self).spec_filled(0),
            !on ==> *final(self) == *old(self),
    {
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
        proof {
            assert((CELLS as int / columns as int >= 1) == (columns <= CELLS)) by (nonlinear_arith)
                requires
                    0 < columns,
            ;
        }
        if rows == 0 {
            return false;
        }
        proof {
            proofs::lemma_grid(
                width as int,
                height as int,
                stride as int,
                columns as int,
                rows as int,
            );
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
    pub fn is_on(&self) -> (on: bool)
        ensures
            on == self.spec_is_on(),
    {
        self.rows > 0
    }

    /// Clears the whole screen to the pixel value `background`, which the text is drawn on from
    /// now on, and starts over at the top left: the panic screen. It also takes the screen back
    /// after the console's owner handed it over (see [`Self::start`]): it repaints every pixel, over
    /// whatever the other user drew. If that user still draws, its pixels may show over the
    /// console's.
    pub fn restart(&mut self, background: u32)
        requires
            old(self).fits(),
        ensures
            final(self).wf(),
            final(self).spec_pixels() == old(self).spec_pixels(),
            final(self).spec_format() == old(self).spec_format(),
            final(self).spec_filled(background),
            final(self)@ == old(self)@.clear(),
    {
        self.clear(background);
    }

    /// Writes `bytes` as text. A line feed starts a new line, and every other byte that isn't
    /// printable ASCII shows as `?`.
    pub fn write(&mut self, bytes: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_grid(*old(self)),
            final(self)@ == if old(self).spec_is_on() {
                old(self)@.write(bytes@)
            } else {
                old(self)@
            },
    {
        if self.rows == 0 {
            return;
        }
        let mut i = 0;
        while i < bytes.len()
            invariant
                i <= bytes@.len(),
                self.wf(),
                self.rows > 0,
                self.same_grid(*old(self)),
                self@ == old(self)@.write(bytes@.take(i as int)),
            decreases bytes@.len() - i,
        {
            self.put(bytes[i]);
            proof {
                assert(bytes@.take(i + 1).drop_last() =~= bytes@.take(i as int));
            }
            i += 1;
        }
        proof {
            assert(bytes@.take(i as int) =~= bytes@);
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
    pub fn write_clipped(&mut self, bytes: &[u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).same_grid(*old(self)),
            final(self)@ == old(self)@.write(
                bytes@.take(spec::clipped(bytes@, old(self)@.columns - old(self)@.column)),
            ),
    {
        let mut i = 0;
        proof {
            assert(bytes@.skip(0) =~= bytes@);
        }
        while i < bytes.len() && self.column < self.columns && bytes[i] != b'\n'
            invariant
                i <= bytes@.len(),
                self.wf(),
                self.same_grid(*old(self)),
                self.column == old(self).column + i,
                self@ == old(self)@.write(bytes@.take(i as int)),
                spec::clipped(bytes@, old(self).columns - old(self).column) == i + spec::clipped(
                    bytes@.skip(i as int),
                    self.columns - self.column,
                ),
            decreases bytes@.len() - i,
        {
            self.put(bytes[i]);
            proof {
                assert(bytes@.take(i + 1).drop_last() =~= bytes@.take(i as int));
                assert(bytes@.skip(i as int).skip(1) =~= bytes@.skip(i + 1));
            }
            i += 1;
        }
    }

    /// Clears the whole screen to `background`, and starts over at the top left.
    fn clear(&mut self, background: u32)
        requires
            old(self).fits(),
        ensures
            final(self).wf(),
            final(self).same_grid(Gop { background, ..*old(self) }),
            final(self).spec_filled(background),
            final(self)@ == old(self)@.clear(),
    {
        self.background = background;
        self.row = 0;
        self.column = 0;
        let mut cell = 0;
        while cell < CELLS
            invariant
                cell <= CELLS,
                self.fits(),
                *self == (Gop { cells: self.cells, background, row: 0, column: 0, ..*old(self) }),
                forall|i: int| 0 <= i < cell ==> self.cells@[i] == b' ',
            decreases CELLS - cell,
        {
            self.cells[cell] = b' ';
            cell += 1;
        }
        let ghost cells = self.cells;
        let mut at = 0;
        while at < self.size
            invariant
                at <= self.size,
                self.fits(),
                *self == (Gop {
                    pixels: self.pixels,
                    cells,
                    background,
                    row: 0,
                    column: 0,
                    ..*old(self)
                }),
                forall|i: int| 0 <= i < at ==> self.pixels@[i] == background,
            decreases self.size - at,
        {
            self.pixels.store(at, background);
            at += 1;
        }
        proof {
            proofs::lemma_blank_shows(*self);
            assert(self@.cells =~= spec::blank(self.rows * self.columns));
        }
    }

    /// Writes `byte`.
    fn put(&mut self, byte: u8)
        requires
            old(self).wf(),
            old(self).rows > 0,
        ensures
            final(self).wf(),
            final(self).same_grid(*old(self)),
            final(self)@ == old(self)@.put(byte),
    {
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
    fn new_line(&mut self)
        requires
            old(self).wf(),
            old(self).rows > 0,
        ensures
            final(self).wf(),
            final(self).same_grid(*old(self)),
            final(self)@ == old(self)@.new_line(),
    {
        self.column = 0;
        if self.row + 1 < self.rows {
            self.row += 1;
        } else {
            self.scroll();
        }
    }

    /// Moves every row up by one and clears the bottom row. It draws only the cells whose character
    /// changes.
    fn scroll(&mut self)
        requires
            old(self).wf(),
            old(self).rows > 0,
        ensures
            final(self).wf(),
            final(self).same_but_text(*old(self)),
            final(self)@.cells == old(self)@.cells.skip(old(self).columns as int) + spec::blank(
                old(self).columns as int,
            ),
    {
        let ghost scrolled = self@.cells.skip(self.columns as int) + spec::blank(
            self.columns as int,
        );
        let mut row = 0;
        while row < self.rows
            invariant
                row <= self.rows,
                self.wf(),
                self.same_but_text(*old(self)),
                scrolled == old(self)@.cells.skip(self.columns as int) + spec::blank(
                    self.columns as int,
                ),
                forall|i: int|
                    0 <= i < row * self.columns ==> #[trigger] self@.cells[i] == scrolled[i],
                forall|i: int|
                    row * self.columns <= i < self.rows * self.columns ==> self@.cells[i] == old(
                        self,
                    )@.cells[i],
            decreases self.rows - row,
        {
            proof {
                proofs::lemma_row(row as int, self.rows as int, self.columns as int);
            }
            let start = row * self.columns;
            let mut column = 0;
            while column < self.columns
                invariant
                    column <= self.columns,
                    row < self.rows,
                    start == row * self.columns,
                    (row + 1) * self.columns == start + self.columns,
                    (row + 1) * self.columns <= self.rows * self.columns <= CELLS,
                    row + 1 < self.rows ==> (row + 2) * self.columns <= self.rows * self.columns,
                    (row + 2) * self.columns == start + 2 * self.columns,
                    self.wf(),
                    self.same_but_text(*old(self)),
                    scrolled == old(self)@.cells.skip(self.columns as int) + spec::blank(
                        self.columns as int,
                    ),
                    forall|i: int|
                        0 <= i < start + column ==> #[trigger] self@.cells[i] == scrolled[i],
                    forall|i: int|
                        start + column <= i < self.rows * self.columns ==> self@.cells[i] == old(
                            self,
                        )@.cells[i],
                decreases self.columns - column,
            {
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
        proof {
            proofs::lemma_row(0, self.rows as int, self.columns as int);
            assert(self@.cells =~= scrolled);
        }
    }

    /// Puts the character `byte` in the cell at `row` and `column`, and draws it unless the cell
    /// shows it already.
    fn set(&mut self, row: usize, column: usize, byte: u8)
        requires
            old(self).wf(),
            row < old(self).rows,
            column < old(self).columns,
        ensures
            final(self).wf(),
            final(self).same_but_text(*old(self)),
            final(self)@.cells == old(self)@.cells.update(row * old(self).columns + column, byte),
    {
        proof {
            proofs::lemma_row(row as int, self.rows as int, self.columns as int);
        }
        let cell = row * self.columns + column;
        if self.cells[cell] != byte {
            self.cells[cell] = byte;
            proof {
                proofs::lemma_others_shown(*old(self), *self, row as int, column as int, byte);
            }
            self.draw(row, column, byte);
        }
        proof {
            assert(self@.cells =~= old(self)@.cells.update(cell as int, byte));
        }
    }

    /// Draws the character `byte` in the cell at `row` and `column`, which holds it.
    fn draw(&mut self, row: usize, column: usize, byte: u8)
        requires
            old(self).fits(),
            row < old(self).rows,
            column < old(self).columns,
            old(self).cells@[row * old(self).columns + column] == byte,
            old(self).shows_but(row as int, column as int),
        ensures
            final(self).wf(),
            *final(self) == (Gop { pixels: final(self).pixels, ..*old(self) }),
    {
        let glyph = font::glyph(byte);
        let mut y = 0;
        while y < CELL
            invariant
                y <= CELL,
                row < self.rows,
                column < self.columns,
                glyph@ == font::spec::glyph(byte),
                old(self).fits(),
                self.fits(),
                *self == (Gop { pixels: self.pixels, ..*old(self) }),
                self.drawn(old(self).pixels@, row as int, column as int, byte, y as int, 0),
            decreases CELL - y,
        {
            proof {
                proofs::lemma_offset(*self, row as int, column as int, y as int);
            }
            let bits = glyph[y / SCALE];
            let line = (row * CELL + y) * self.stride + column * CELL;
            let mut x = 0;
            while x < CELL
                invariant
                    x <= CELL,
                    y < CELL,
                    row < self.rows,
                    column < self.columns,
                    bits == font::spec::glyph(byte)[y as int / SCALE as int],
                    line == spec::offset(
                        self.stride as int,
                        row as int,
                        column as int,
                        y as int,
                        0,
                    ),
                    line + CELL <= self.size,
                    old(self).fits(),
                    self.fits(),
                    *self == (Gop { pixels: self.pixels, ..*old(self) }),
                    self.drawn(
                        old(self).pixels@,
                        row as int,
                        column as int,
                        byte,
                        y as int,
                        x as int,
                    ),
                decreases CELL - x,
            {
                let lit = (bits >> ((x / SCALE) as u8)) & 1 != 0;
                let pixel = if lit {
                    self.color
                } else {
                    self.background
                };
                let ghost before = *self;
                self.pixels.store(line + x, pixel);
                proof {
                    proofs::lemma_store(
                        before,
                        *self,
                        old(self).pixels@,
                        row as int,
                        column as int,
                        byte,
                        y as int,
                        x as int,
                    );
                }
                x += 1;
            }
            y += 1;
        }
        proof {
            proofs::lemma_drawn_shows(*old(self), *self, row as int, column as int, byte);
        }
    }
}

} // verus!
