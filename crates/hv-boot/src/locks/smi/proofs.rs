// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bits of SMI_EN.

use vstd::prelude::*;

use super::{BIOS_RLS, EOS, GBL_SMI_EN};

verus! {

/// The switch is one bit: two registers that differ there have one of them on.
pub(super) proof fn lemma_switch(value: u32)
    ensures
        value & GBL_SMI_EN == 0 || value & GBL_SMI_EN == GBL_SMI_EN,
        GBL_SMI_EN != 0,
{
    assert(value & 1 == 0 || value & 1 == 1) by (bit_vector);
    assert(1u32 << 0 == 1) by (bit_vector);
}

/// `turned` changes the switch, clears EOS and BIOS_RLS, and keeps every other bit.
pub(super) proof fn lemma_turned(value: u32)
    ensures
        ({
            let r = (value ^ GBL_SMI_EN) & !(EOS | BIOS_RLS);
            &&& r & (EOS | BIOS_RLS) == 0
            &&& r & GBL_SMI_EN != 0 <==> value & GBL_SMI_EN == 0
            &&& r | GBL_SMI_EN | EOS | BIOS_RLS == value | GBL_SMI_EN | EOS | BIOS_RLS
        }),
{
    assert(1u32 << 0 == 1 && 1u32 << 1 == 2 && 1u32 << 7 == 0x80) by (bit_vector);
    let r = (value ^ 1) & !(2u32 | 0x80);
    assert(r & (2u32 | 0x80) == 0 && (r & 1 != 0 <==> value & 1 == 0) && r | 1 | 2 | 0x80 == value
        | 1 | 2 | 0x80) by (bit_vector)
        requires
            r == (value ^ 1) & !(2u32 | 0x80),
    ;
}

} // verus!
