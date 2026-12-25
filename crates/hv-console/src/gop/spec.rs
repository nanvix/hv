// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where the console draws: a grid of character cells that lies on the screen.

use vstd::prelude::*;

use super::{CELL, CELLS, Gop};

verus! {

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

impl Gop {
    /// Whether the console has a screen.
    pub open(super) spec fn spec_is_on(&self) -> bool {
        self.rows > 0
    }

    /// How many pixels the console may store to, from the framebuffer's first one on.
    pub open(super) spec fn spec_pixels(&self) -> usize {
        self.size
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

    /// The console's invariant: the grid lies on the screen, and the next character's cell on the grid.
    pub open(super) spec fn wf(&self) -> bool {
        &&& self.pixels@.len() == self.size
        &&& self.rows * self.columns <= CELLS
        &&& self.columns * CELL <= self.stride
        &&& self.rows * CELL * self.stride <= self.size
        &&& self.rows == 0 ==> self.columns == 0 && self.size == 0
        &&& self.rows > 0 ==> self.columns > 0 && self.row < self.rows
        &&& self.column <= self.columns
    }
}

} // verus!
