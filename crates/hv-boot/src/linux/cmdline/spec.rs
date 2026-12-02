// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which command lines hv accepts, and what it writes for them.

use vstd::prelude::*;

use super::SUFFIX;

verus! {

/// Linux's `isspace`: a space, or a tab, line feed, vertical tab, form feed, or carriage return.
pub open spec fn space(c: u8) -> bool {
    c == 0x20 || (0x09 <= c && c <= 0x0d)
}

/// A `--` token starts at `i` in `s`.
pub open spec fn dashes(s: Seq<u8>, i: int) -> bool {
    &&& 0 <= i && i + 2 <= s.len()
    &&& i == 0 || space(s[i - 1])
    &&& s[i] == 0x2d && s[i + 1] == 0x2d
    &&& i + 2 == s.len() || space(s[i + 2])
}

/// hv accepts `user` as the root's command line for a kernel whose `cmdline_size` is `max`: with
/// [`SUFFIX`] it fits, and it has neither a NUL nor a `--` token.
pub open spec fn valid(user: Seq<u8>, max: int) -> bool {
    &&& user.len() + SUFFIX@.len() <= max
    &&& forall|j: int| 0 <= j < user.len() ==> #[trigger] user[j] != 0
    &&& forall|j: int| !#[trigger] dashes(user, j)
}

/// The command line that hv writes for `user`, NUL included.
pub open spec fn line(user: Seq<u8>) -> Seq<u8> {
    user + SUFFIX@ + seq![0u8]
}

} // verus!
