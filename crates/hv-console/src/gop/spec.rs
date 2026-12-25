// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the console shows: a text screen, and the pixels that show it.

use vstd::math::min;
use vstd::prelude::*;

use super::{CELL, CELLS, Gop, SCALE, font};

verus! {

/// A text screen: a grid of `columns` by `rows` cells, and the cell that the next character goes to.
pub struct Text {
    pub columns: int,
    pub rows: int,
    /// The character in each cell, row by row.
    pub cells: Seq<u8>,
    pub row: int,
    /// It reaches `columns` at the end of a full row, which wraps before the next character.
    pub column: int,
}

/// `cells` empty cells.
pub open spec fn blank(cells: int) -> Seq<u8> {
    Seq::new(cells as nat, |i: int| b' ')
}

impl Text {
    /// The empty screen of the same size, whose next character goes to the top left.
    pub open spec fn clear(self) -> Text {
        Text { cells: blank(self.rows * self.columns), row: 0, column: 0, ..self }
    }

    /// The screen after a line feed: the next character goes to the start of the next row, for
    /// which every row moves up by one if there's none.
    pub open spec fn new_line(self) -> Text {
        if self.row + 1 < self.rows {
            Text { row: self.row + 1, column: 0, ..self }
        } else {
            Text { cells: self.cells.skip(self.columns) + blank(self.columns), column: 0, ..self }
        }
    }

    /// The screen after `byte`: a line feed, or a character, which goes to the next row if this one
    /// is full.
    pub open spec fn put(self, byte: u8) -> Text {
        if byte == b'\n' {
            self.new_line()
        } else {
            let text = if self.column == self.columns {
                self.new_line()
            } else {
                self
            };
            Text {
                cells: text.cells.update(text.row * text.columns + text.column, byte),
                column: text.column + 1,
                ..text
            }
        }
    }

    /// The screen after `bytes`.
    pub open spec fn write(self, bytes: Seq<u8>) -> Text
        decreases bytes.len(),
    {
        if bytes.len() == 0 {
            self
        } else {
            self.write(bytes.drop_last()).put(bytes.last())
        }
    }
}

/// The empty screen that a framebuffer of `width` by `height` visible pixels has room for, with no
/// more rows than hv has memory for the text of.
pub open(super) spec fn screen(width: int, height: int) -> Text {
    let columns = width / CELL as int;
    let rows = min(height / CELL as int, CELLS as int / columns);
    Text { columns, rows, cells: blank(rows * columns), row: 0, column: 0 }
}

/// How many of `bytes` fit on a row that has room for `room` more characters: those before the
/// first line feed, but no more than `room`.
pub open spec fn clipped(bytes: Seq<u8>, room: int) -> int
    decreases bytes.len(),
{
    if bytes.len() == 0 || room <= 0 || bytes[0] == b'\n' {
        0
    } else {
        1 + clipped(bytes.skip(1), room - 1)
    }
}

/// The offset of the pixel at scan line `y` and column `x` of the cell at `row` and `column`, if the
/// scan lines start `stride` pixels apart.
pub open(super) spec fn offset(stride: int, row: int, column: int, y: int, x: int) -> int {
    (row * CELL + y) * stride + (column * CELL + x)
}

/// Whether the console takes a framebuffer of `size` bytes, with `height` scan lines of `width`
/// pixels that start `stride` pixels apart: they fit in it, and it has room for a cell, but for no
/// more cells in a row than hv has memory for the text of.
pub open(super) spec fn has_room(size: int, width: int, height: int, stride: int) -> bool {
    &&& CELL <= width <= stride
    &&& CELL <= height
    &&& stride * height <= size / 4
    &&& width / CELL as int <= CELLS
}

/// Whether the character `byte` is lit at scan line `y` and column `x` of its cell, which shows its
/// glyph at [`SCALE`] times its size.
pub open(super) spec fn lit(byte: u8, y: int, x: int) -> bool {
    (font::spec::glyph(byte)[y / SCALE as int] >> ((x / SCALE as int) as u8)) & 1 != 0
}

impl View for Gop {
    type V = Text;

    /// The text that the console shows.
    open(super) spec fn view(&self) -> Text {
        Text {
            columns: self.columns as int,
            rows: self.rows as int,
            cells: self.cells@.take(self.rows * self.columns),
            row: self.row as int,
            column: self.column as int,
        }
    }
}

impl Gop {
    /// Whether the console has a screen.
    pub open(super) spec fn spec_is_on(&self) -> bool {
        self.rows > 0
    }

    /// How many pixels the console may store to, from the framebuffer's first one on.
    pub open(super) spec fn spec_pixels(&self) -> usize {
        self.size
    }

    /// How far apart the scan lines start, in pixels, and the pixel value of the text.
    pub open(super) spec fn spec_format(&self) -> (usize, u32) {
        (self.stride, self.color)
    }

    /// Whether the text is drawn on the pixel value `pixel`, and hv last stored that in every pixel,
    /// padding included.
    pub open(super) spec fn spec_filled(&self, pixel: u32) -> bool {
        &&& self.background == pixel
        &&& forall|i: int| 0 <= i < self.size ==> #[trigger] self.pixels@[i] == pixel
    }

    /// Whether the pixel at scan line `y` and column `x` of the cell at `row` and `column` is on the
    /// screen's grid.
    pub open(super) spec fn on_grid(&self, row: int, column: int, y: int, x: int) -> bool {
        &&& 0 <= row < self.rows
        &&& 0 <= column < self.columns
        &&& 0 <= y < CELL
        &&& 0 <= x < CELL
    }

    /// The color of the character `byte` at scan line `y` and column `x` of its cell.
    pub open(super) spec fn color_of(&self, byte: u8, y: int, x: int) -> u32 {
        if lit(byte, y, x) {
            self.color
        } else {
            self.background
        }
    }

    /// Whether the framebuffer shows the text, pixel by pixel.
    pub open(super) spec fn shows(&self) -> bool {
        forall|row: int, column: int, y: int, x: int|
            #![trigger offset(self.stride as int, row, column, y, x)]
            self.on_grid(row, column, y, x) ==> self.pixels@[offset(
                self.stride as int,
                row,
                column,
                y,
                x,
            )] == self.color_of(self.cells@[row * self.columns + column], y, x)
    }

    /// Whether the framebuffer shows the text, but for the cell at `row` and `column`.
    pub open(super) spec fn shows_but(&self, row: int, column: int) -> bool {
        forall|r: int, c: int, y: int, x: int|
            #![trigger offset(self.stride as int, r, c, y, x)]
            self.on_grid(r, c, y, x) && !(r == row && c == column) ==> self.pixels@[offset(
                self.stride as int,
                r,
                c,
                y,
                x,
            )] == self.color_of(self.cells@[r * self.columns + c], y, x)
    }

    /// Whether the grid's pixels are those of `before`, but for the cell at `row` and `column`, which
    /// shows the character `byte` on its scan lines above `y`, and left of `x` on that one.
    pub open(super) spec fn drawn(
        &self,
        before: Seq<u32>,
        row: int,
        column: int,
        byte: u8,
        y: int,
        x: int,
    ) -> bool {
        forall|r: int, c: int, v: int, u: int|
            #![trigger offset(self.stride as int, r, c, v, u)]
            self.on_grid(r, c, v, u) ==> self.pixels@[offset(self.stride as int, r, c, v, u)]
                == if r == row && c == column && (v < y || v == y && u < x) {
                self.color_of(byte, v, u)
            } else {
                before[offset(self.stride as int, r, c, v, u)]
            }
    }

    /// Whether the console draws on the same grid, in the same colors, as `old`.
    pub open(super) spec fn same_grid(&self, old: Gop) -> bool {
        *self == (Gop {
            pixels: self.pixels,
            cells: self.cells,
            row: self.row,
            column: self.column,
            ..old
        })
    }

    /// Whether only the text and the framebuffer may differ from `old`'s.
    pub open(super) spec fn same_but_text(&self, old: Gop) -> bool {
        *self == (Gop { pixels: self.pixels, cells: self.cells, ..old })
    }

    /// Whether the grid lies on the screen, and the next character's cell on the grid.
    pub open(super) spec fn fits(&self) -> bool {
        &&& self.pixels@.len() == self.size
        &&& self.rows * self.columns <= CELLS
        &&& self.columns * CELL <= self.stride
        &&& self.rows * CELL * self.stride <= self.size
        &&& self.rows == 0 ==> self.columns == 0 && self.size == 0
        &&& self.rows > 0 ==> self.columns > 0 && self.row < self.rows
        &&& self.column <= self.columns
    }

    /// The console's invariant: it draws on the screen only, and the screen shows its text.
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.fits()
        &&& self.shows()
    }
}

} // verus!
