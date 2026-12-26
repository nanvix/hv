// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the console: where the cells' pixels are, and that drawing one cell changes no other.

use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
use vstd::prelude::*;

use super::font;
use super::spec::{lit, offset};
use super::{CELL, CELLS, Gop};

verus! {

/// A grid of `columns` by `rows` cells lies on a screen of `width` by `height` pixels.
pub(super) proof fn lemma_grid(width: int, height: int, stride: int, columns: int, rows: int)
    requires
        CELL <= width <= stride,
        CELL <= height,
        columns == width / CELL as int,
        0 < rows <= height / CELL as int,
        rows <= CELLS as int / columns,
    ensures
        0 < columns,
        columns * CELL <= stride,
        rows * columns <= CELLS,
        rows * CELL * stride <= stride * height,
{
    assert(rows * columns <= (CELLS as int / columns) * columns <= CELLS) by (nonlinear_arith)
        requires
            0 < columns,
            0 < rows <= CELLS as int / columns,
    ;
    assert(rows * CELL * stride <= stride * height) by (nonlinear_arith)
        requires
            rows * CELL <= height,
            0 <= stride,
    ;
}

/// Where the cells of `row`, one of `rows`, are in the text.
pub(super) proof fn lemma_row(row: int, rows: int, columns: int)
    requires
        0 <= row < rows,
        0 <= columns,
    ensures
        0 <= row * columns,
        (row + 1) * columns == row * columns + columns,
        (row + 2) * columns == row * columns + 2 * columns,
        (row + 1) * columns <= rows * columns,
        row + 1 < rows ==> (row + 2) * columns <= rows * columns,
{
    assert((row + 1) * columns == row * columns + columns) by (nonlinear_arith);
    assert((row + 2) * columns == row * columns + 2 * columns) by (nonlinear_arith);
    assert(0 <= row * columns) by (nonlinear_arith)
        requires
            0 <= row,
            0 <= columns,
    ;
    assert((row + 1) * columns <= rows * columns) by (nonlinear_arith)
        requires
            row + 1 <= rows,
            0 <= columns,
    ;
    if row + 1 < rows {
        assert((row + 2) * columns <= rows * columns) by (nonlinear_arith)
            requires
                row + 2 <= rows,
                0 <= columns,
        ;
    }
}

/// Two cells of the text are different bytes of it.
proof fn lemma_cells_differ(columns: int, r1: int, c1: int, r2: int, c2: int)
    requires
        0 <= c1 < columns,
        0 <= c2 < columns,
        !(r1 == r2 && c1 == c2),
    ensures
        r1 * columns + c1 != r2 * columns + c2,
{
    if r1 * columns + c1 == r2 * columns + c2 {
        lemma_fundamental_div_mod_converse(r1 * columns + c1, columns, r1, c1);
        lemma_fundamental_div_mod_converse(r2 * columns + c2, columns, r2, c2);
    }
}

/// The pixels of scan line `y` of the cell at `row` and `column` lie on the screen, and no step of
/// their offset's computation overflows.
pub(super) proof fn lemma_offset(gop: Gop, row: int, column: int, y: int)
    requires
        gop.fits(),
        0 <= row < gop.rows,
        0 <= column < gop.columns,
        0 <= y < CELL,
    ensures
        0 <= row * CELL + y < gop.rows * CELL <= gop.size,
        0 <= (row * CELL + y) * gop.stride <= gop.size,
        0 <= offset(gop.stride as int, row, column, y, 0),
        offset(gop.stride as int, row, column, y, 0) + CELL <= gop.size,
{
    let (line, stride) = (row * CELL + y, gop.stride as int);
    assert((line + 1) * stride <= gop.rows * CELL * stride) by (nonlinear_arith)
        requires
            line + 1 <= gop.rows * CELL,
            0 <= stride,
    ;
    assert((line + 1) * stride == line * stride + stride) by (nonlinear_arith);
    assert(0 <= line * stride) by (nonlinear_arith)
        requires
            0 <= line,
            0 <= stride,
    ;
    assert(gop.rows * CELL <= gop.rows * CELL * stride) by (nonlinear_arith)
        requires
            0 <= gop.rows,
            1 <= stride,
    ;
}

/// Two pixels of the grid are different pixels of the screen.
proof fn lemma_offsets_differ(
    stride: int,
    r1: int,
    c1: int,
    y1: int,
    x1: int,
    r2: int,
    c2: int,
    y2: int,
    x2: int,
)
    requires
        0 <= y1 < CELL,
        0 <= y2 < CELL,
        0 <= x1 < CELL,
        0 <= x2 < CELL,
        0 <= c1,
        0 <= c2,
        c1 * CELL + CELL <= stride,
        c2 * CELL + CELL <= stride,
        !(r1 == r2 && c1 == c2 && y1 == y2 && x1 == x2),
    ensures
        offset(stride, r1, c1, y1, x1) != offset(stride, r2, c2, y2, x2),
{
    let (at1, at2) = (offset(stride, r1, c1, y1, x1), offset(stride, r2, c2, y2, x2));
    if at1 == at2 {
        lemma_fundamental_div_mod_converse(at1, stride, r1 * CELL + y1, c1 * CELL + x1);
        lemma_fundamental_div_mod_converse(at2, stride, r2 * CELL + y2, c2 * CELL + x2);
    }
}

/// Storing the color of a pixel of the cell at `row` and `column` draws that pixel, and no other.
pub(super) proof fn lemma_store(
    before: Gop,
    after: Gop,
    pixels: Seq<u32>,
    row: int,
    column: int,
    byte: u8,
    y: int,
    x: int,
)
    requires
        before.fits(),
        before.on_grid(row, column, y, x),
        before.drawn(pixels, row, column, byte, y, x),
        after == (Gop { pixels: after.pixels, ..before }),
        after.pixels@ == before.pixels@.update(
            offset(before.stride as int, row, column, y, x),
            before.color_of(byte, y, x),
        ),
        0 <= offset(before.stride as int, row, column, y, x) < before.pixels@.len(),
    ensures
        after.drawn(pixels, row, column, byte, y, x + 1),
{
    let stride = before.stride as int;
    assert forall|r: int, c: int, v: int, u: int|
        #![trigger offset(stride, r, c, v, u)]
        after.on_grid(r, c, v, u) implies after.pixels@[offset(stride, r, c, v, u)] == if r == row
        && c == column && (v < y || v == y && u < x + 1) {
        after.color_of(byte, v, u)
    } else {
        pixels[offset(stride, r, c, v, u)]
    } by {
        if !(r == row && c == column && v == y && u == x) {
            lemma_offsets_differ(stride, r, c, v, u, row, column, y, x);
        }
        assert(before.on_grid(r, c, v, u));
    }
}

/// A console whose framebuffer shows every other cell shows all of them, once it has drawn this one.
pub(super) proof fn lemma_drawn_shows(before: Gop, after: Gop, row: int, column: int, byte: u8)
    requires
        before.shows_but(row, column),
        before.cells@[row * before.columns + column] == byte,
        after == (Gop { pixels: after.pixels, ..before }),
        after.drawn(before.pixels@, row, column, byte, CELL as int, 0),
    ensures
        after.shows(),
{
    let stride = before.stride as int;
    assert(after.stride == before.stride);
    assert forall|r: int, c: int, y: int, x: int|
        #![trigger offset(stride, r, c, y, x)]
        after.on_grid(r, c, y, x) implies after.pixels@[offset(stride, r, c, y, x)]
        == after.color_of(after.cells@[r * after.columns + c], y, x) by {
        if r == row && c == column {
            assert(after.cells@[r * after.columns + c] == byte);
        } else {
            assert(before.on_grid(r, c, y, x));
        }
    }
}

/// A character that goes to one cell leaves every other as the framebuffer shows it.
pub(super) proof fn lemma_others_shown(before: Gop, after: Gop, row: int, column: int, byte: u8)
    requires
        before.shows(),
        0 <= row,
        0 <= column < before.columns,
        row * before.columns + column < CELLS,
        after == (Gop { cells: after.cells, ..before }),
        after.cells@ == before.cells@.update(row * before.columns + column, byte),
    ensures
        after.shows_but(row, column),
{
    let (stride, columns) = (before.stride as int, before.columns as int);
    assert forall|r: int, c: int, y: int, x: int|
        #![trigger offset(stride, r, c, y, x)]
        after.on_grid(r, c, y, x) && !(r == row && c == column) implies after.pixels@[offset(
        stride,
        r,
        c,
        y,
        x,
    )] == after.color_of(after.cells@[r * columns + c], y, x) by {
        assert(before.on_grid(r, c, y, x));
        lemma_cells_differ(columns, r, c, row, column);
    }
}

/// A screen of one color shows empty cells.
pub(super) proof fn lemma_blank_shows(gop: Gop)
    requires
        gop.fits(),
        forall|i: int| 0 <= i < CELLS ==> gop.cells@[i] == b' ',
        forall|i: int| 0 <= i < gop.size ==> gop.pixels@[i] == gop.background,
    ensures
        gop.shows(),
{
    let (stride, columns) = (gop.stride as int, gop.columns as int);
    assert forall|r: int, c: int, y: int, x: int|
        #![trigger offset(stride, r, c, y, x)]
        gop.on_grid(r, c, y, x) implies gop.pixels@[offset(stride, r, c, y, x)] == gop.color_of(
        gop.cells@[r * columns + c],
        y,
        x,
    ) by {
        lemma_offset(gop, r, c, y);
        lemma_row(r, gop.rows as int, columns);
        lemma_space_dark(y, x);
    }
}

/// The space has no lit pixel.
proof fn lemma_space_dark(y: int, x: int)
    requires
        0 <= y < CELL,
        0 <= x < CELL,
    ensures
        !lit(b' ', y, x),
{
    font::spec::lemma_space(y / super::SCALE as int);
    let shift = (x / super::SCALE as int) as u8;
    assert((0u8 >> shift) & 1 == 0) by (bit_vector);
}

} // verus!
