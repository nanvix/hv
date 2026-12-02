// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which command lines hv accepts, and what it writes for them.

use vstd::prelude::*;

use super::SUFFIX;

verus! {

/// Linux's `isspace`, whose table (`lib/ctype.c`) is Latin-1: a space, a tab, line feed, vertical
/// tab, form feed, or carriage return, or a no-break space.
pub open spec fn space(c: u8) -> bool {
    c == 0x20 || (0x09 <= c && c <= 0x0d) || c == 0xa0
}

/// A token that ends the kernel's parameters starts at `i` in `s`: `--`, or `"--"`, which
/// Linux's `next_arg` unquotes.
pub open spec fn dashes(s: Seq<u8>, i: int) -> bool {
    &&& 0 <= i
    &&& i == 0 || space(s[i - 1])
    &&& {
        ||| {
            &&& i + 2 <= s.len()
            &&& s[i] == 0x2d && s[i + 1] == 0x2d
            &&& i + 2 == s.len() || space(s[i + 2])
        }
        ||| {
            &&& i + 4 <= s.len()
            &&& s[i] == 0x22 && s[i + 1] == 0x2d && s[i + 2] == 0x2d && s[i + 3] == 0x22
            &&& i + 4 == s.len() || space(s[i + 4])
        }
    }
}

/// The number of double quotes in `s`.
pub open spec fn quotes(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        quotes(s.drop_last()) + if s.last() == 0x22 {
            1int
        } else {
            0int
        }
    }
}

/// hv accepts `user` as the root's command line for a kernel whose `cmdline_size` is `max`: with
/// [`SUFFIX`] it fits, it has no NUL and no token that ends the parameters, and its double quotes
/// pair up, so that none is open when hv's parameters start.
pub open spec fn valid(user: Seq<u8>, max: int) -> bool {
    &&& user.len() + SUFFIX@.len() <= max
    &&& forall|j: int| 0 <= j < user.len() ==> #[trigger] user[j] != 0
    &&& forall|j: int| !#[trigger] dashes(user, j)
    &&& quotes(user) % 2 == 0
}

/// The command line that hv writes for `user`, NUL included.
pub open spec fn line(user: Seq<u8>) -> Seq<u8> {
    user + SUFFIX@ + seq![0u8]
}

} // verus!
