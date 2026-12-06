// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about MOV's encodings: bytes encode at most one MOV, of one length, so that a decoder
//! that finds one has the instruction that the bytes hold.

use vstd::prelude::*;

use super::*;
use crate::insn::{Mode, prefix_len};

verus! {

/// Bytes encode at most one MOV, and with one length: the prefixes, the opcode, ModRM, and the SIB
/// byte settle the rest.
pub proof fn lemma_unique(mode: Mode, bytes: Seq<u8>, a: Mov, la: nat, b: Mov, lb: nat)
    requires
        encodes(mode, bytes, a, la),
        encodes(mode, bytes, b, lb),
    ensures
        a == b,
        la == lb,
{
    let start = prefix_len(mode, bytes) as int;
    let asize = address_size(mode, bytes);
    let oa = bytes.subrange(start, la as int);
    let ob = bytes.subrange(start, lb as int);
    assert(oa.len() >= 2 && ob.len() >= 2);
    assert(byte_at(oa, 0) == bytes[start] && byte_at(ob, 0) == bytes[start]);
    assert(byte_at(oa, 1) == bytes[start + 1] && byte_at(ob, 1) == bytes[start + 1]);
    let m = bytes[start + 1];
    if asize != 16 && m & 7 == 4 {
        assert(oa.len() >= 3 && ob.len() >= 3);
        assert(byte_at(oa, 2) == bytes[start + 2] && byte_at(ob, 2) == bytes[start + 2]);
    }
    assert(mem_len(asize, m, byte_at(oa, 2)) == mem_len(asize, m, byte_at(ob, 2)));
    assert(oa.len() == ob.len());
    assert(oa =~= ob);
}

} // verus!
