// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! INIT is idempotent, and it overwrites everything that a SIPI sets.

use vstd::prelude::*;

use super::*;
use crate::regs::*;

verus! {

/// A register that INIT gave a state can keep it through another INIT, and two INITs allow
/// exactly what one allows. So an INIT that reaches a processor that an INIT has just reset, such
/// as the INIT level de-assert that Linux sends after each INIT, changes nothing.
pub proof fn lemma_init_idempotent(r: Reg, signature: u32, pre: Value, mid: Value, post: Value)
    requires
        allows(after_init(r, signature), pre, mid),
    ensures
        allows(after_init(r, signature), mid, mid),
        allows(after_init(r, signature), mid, post) ==> allows(after_init(r, signature), pre, post),
{
    if let Effect::Bits { keep, set } = after_init(r, signature) {
        if let Value::Bits(v) = pre {
            assert((((v & keep) | set) & keep) | set == (v & keep) | set) by (bit_vector);
        }
    }
}

/// INIT sets every register that a SIPI changes (RIP and CS) to a value that doesn't depend on the
/// register's old one. So a SIPI followed by INIT leaves the state that INIT alone leaves.
pub proof fn lemma_init_overwrites_sipi(
    r: Reg,
    signature: u32,
    vector: u8,
    a: Value,
    b: Value,
    post: Value,
)
    requires
        !(after_sipi(r, vector) is Kept),
        a is Bits == b is Bits,
    ensures
        allows(after_init(r, signature), a, post) == allows(after_init(r, signature), b, post),
{
    if let (Value::Bits(x), Value::Bits(y)) = (a, b) {
        assert((x & 0) | 0xfff0 == (y & 0) | 0xfff0) by (bit_vector);
    }
}

} // verus!
