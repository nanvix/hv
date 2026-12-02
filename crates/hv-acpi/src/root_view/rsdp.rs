// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's RSDP, which leads the root to its copies of the RSDT and the XSDT.
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use crate::rsdp::spec::{spec_rsdp, valid_rsdp};
use crate::rsdp::{Rsdp, SIGNATURE, V1_LEN, V2_LEN};
#[cfg(verus_only)]
use crate::write::spec::same_outside;
use crate::write::{copy, seal, write_u32, write_u64};
use vstd::prelude::*;

verus! {

/// Writes the root's RSDP to `out[off..off + 36]`: the firmware's OEM ID and revision, `rsdt` and
/// `xsdt` as the addresses of the root tables, and both checksums. Revisions before 2 have no XSDT,
/// so OSPM reads only the first 20 bytes.
pub fn write_rsdp(firmware: &Rsdp, rsdt: u32, xsdt: u64, out: &mut [u8], off: usize)
    requires
        off + V2_LEN <= old(out).len(),
    ensures
        same_outside(old(out)@, final(out)@, off as int, off + V2_LEN),
        valid_rsdp(final(out)@.subrange(off as int, off + V2_LEN)),
        spec_rsdp(final(out)@.subrange(off as int, off + V2_LEN)) == (Rsdp {
            oem_id: firmware.oem_id,
            revision: firmware.revision,
            rsdt_address: rsdt,
            xsdt_address: if firmware.revision >= 2 {
                Some(xsdt)
            } else {
                None
            },
        }),
{
    copy(out, off, &SIGNATURE);
    copy(out, off + 9, &firmware.oem_id);
    out[off + 15] = firmware.revision;
    write_u32(out, off + 16, rsdt);
    write_u32(out, off + 20, V2_LEN as u32);
    write_u64(out, off + 24, xsdt);
    copy(out, off + 33, &[0, 0, 0]);
    let ghost fields = out@;
    seal(out, off, off + V1_LEN, off + 8);
    let ghost first = out@;
    seal(out, off, off + V2_LEN, off + 32);
    proof {
        let c = out@.subrange(off as int, off + V2_LEN);
        assert forall|i: int| 0 <= i < V2_LEN && i != 8 && i != 32 implies #[trigger] c[i]
            == fields[off + i] by {
            assert(c[i] == out@[off + i]);
        }
        assert(c.subrange(0, 8) =~= SIGNATURE@);
        assert(c.subrange(0, V1_LEN as int) =~= first.subrange(off as int, off + V1_LEN));
        assert(c.subrange(0, V2_LEN as int) =~= c);
        assert(spec_rsdp(c).oem_id =~= firmware.oem_id);
    }
}

} // verus!
