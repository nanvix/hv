// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's SSDT, which the root's view adds to present hv-ctl's PCI segment to the root
//! (docs/architecture/hv-ctl.md, "Where it appears").
//!
//! The table is a fixed AML template with the segment, the register window, and the ECAM base
//! written in, and it compiles from this ASL:
//!
//! ```text
//! DefinitionBlock ("", "SSDT", 2, "NANVIX", "HV-CTL", 1)
//! {
//!     Scope (\_SB)
//!     {
//!         Device (HVCT)
//!         {
//!             Name (_HID, EisaId ("PNP0A08"))
//!             Name (_CID, EisaId ("PNP0A03"))
//!             Name (_UID, "hv-ctl")
//!             Name (_SEG, segment)               // WordConst
//!             Name (_BBN, Zero)
//!             Name (_CRS, ResourceTemplate ()
//!             {
//!                 WordBusNumber (ResourceProducer, MinFixed, MaxFixed, PosDecode,
//!                     0, 0, 0, 0, 1)
//!                 QWordMemory (ResourceProducer, PosDecode, MinFixed, MaxFixed, NonCacheable,
//!                     ReadWrite, 0, window, window + 0x1FFF, 0, 0x2000)
//!             })
//!             Method (_OSC, 4)
//!             {
//!                 Return (Arg3)
//!             }
//!         }
//!         Device (HVCR)
//!         {
//!             Name (_HID, EisaId ("PNP0C02"))
//!             Name (_UID, "hv-ctl-ecam")
//!             Name (_CRS, ResourceTemplate ()
//!             {
//!                 Memory32Fixed (ReadWrite, ecam, 0x00100000)
//!             })
//!         }
//!     }
//! }
//! ```
//!
//! `HVCT` is the host bridge of segment S, bus 0, whose one memory window is hv-ctl's register
//! window, and `HVCR` is the motherboard resource that reserves the segment's ECAM range. The
//! `_UID`s are strings, which can't repeat the firmware's integer `_UID`s. `HVCT`'s `_OSC` returns
//! the capabilities that the OS passes it, so it grants every PCIe feature that the OS asks to
//! control: hv keeps none of them. Without it, Linux gives up ASPM on every device of the machine.
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use crate::write::spec::same_outside;
use crate::write::{copy, finish, write_u16, write_u32, write_u64};
use vstd::prelude::*;

verus! {

/// The SSDT's length.
pub const SSDT_LEN: usize = 240;

/// The offset of `_SEG`'s value.
pub const SEGMENT_AT: usize = 91;

/// The offsets of the memory window's minimum and maximum addresses in the host bridge's `_CRS`.
pub const WINDOW_MIN_AT: usize = 139;

pub const WINDOW_MAX_AT: usize = 147;

/// The offset of the ECAM range's base in the motherboard resource's `_CRS`.
pub const ECAM_AT: usize = 230;

/// The SSDT, with zeros in its `Length` and `Checksum` fields and in the fields that
/// [`write_ssdt`] writes. By line: the header (revision 2, OEM ID "NANVIX", OEM table ID "HV-CTL",
/// OEM revision 1, creator ID "NNVX", creator revision 1); `Scope (\_SB_)`; `Device (HVCT)`, its
/// `_HID`, `_CID`, `_UID`, `_SEG`, and `_BBN`; its `_CRS` buffer of 64 bytes, with a
/// `WordBusNumber` for bus 0 to 0, a `QWordMemory` (its granularity, minimum, maximum, translation,
/// and length on lines of their own), and the end tag; its `_OSC`, a method of 4 arguments that
/// returns the last; `Device (HVCR)`, its `_HID` and `_UID`; and its `_CRS` buffer of 14 bytes, with
/// a `Memory32Fixed` of 1 MByte and the end tag.
pub const TEMPLATE: [u8; SSDT_LEN] =
    *b"\
    SSDT\x00\x00\x00\x00\x02\x00NANVIXHV-CTL\x00\x00\x01\x00\x00\x00NNVX\x01\x00\x00\x00\
    \x10\x4b\x0c\\_SB_\
    \x5b\x82\x48\x08HVCT\
    \x08_HID\x0c\x41\xd0\x0a\x08\
    \x08_CID\x0c\x41\xd0\x0a\x03\
    \x08_UID\x0dhv-ctl\x00\
    \x08_SEG\x0b\x00\x00\
    \x08_BBN\x00\
    \x08_CRS\x11\x44\x04\x0a\x40\
    \x88\x0d\x00\x02\x0c\x00\x00\x00\x00\x00\x00\x00\x00\x00\x01\x00\
    \x8a\x2b\x00\x00\x0c\x01\
    \x00\x00\x00\x00\x00\x00\x00\x00\
    \x00\x00\x00\x00\x00\x00\x00\x00\
    \x00\x00\x00\x00\x00\x00\x00\x00\
    \x00\x00\x00\x00\x00\x00\x00\x00\
    \x00\x20\x00\x00\x00\x00\x00\x00\
    \x79\x00\
    \x14\x08_OSC\x04\xa4\x6b\
    \x5b\x82\x38HVCR\
    \x08_HID\x0c\x41\xd0\x0c\x02\
    \x08_UID\x0dhv-ctl-ecam\x00\
    \x08_CRS\x11\x11\x0a\x0e\
    \x86\x09\x00\x01\x00\x00\x00\x00\x00\x00\x10\x00\
    \x79\x00";

/// Writes hv-ctl's SSDT to `out[off..off + SSDT_LEN]`, for segment `segment`, the ECAM range at
/// `ecam`, and the register window at `window`.
pub fn write_ssdt(segment: u16, ecam: u32, window: u64, out: &mut [u8], off: usize)
    requires
        off + SSDT_LEN <= old(out).len(),
        window <= 0xffff_ffff_ffff_e000,
    ensures
        same_outside(old(out)@, final(out)@, off as int, off + SSDT_LEN),
        spec::is_ssdt(final(out)@.subrange(off as int, off + SSDT_LEN), segment, ecam, window),
{
    copy(out, off, &TEMPLATE);
    let ghost s0 = out@;
    write_u16(out, off + SEGMENT_AT, segment);
    let ghost s1 = out@;
    write_u64(out, off + WINDOW_MIN_AT, window);
    let ghost s2 = out@;
    write_u64(out, off + WINDOW_MAX_AT, window + 0x1fff);
    let ghost s3 = out@;
    write_u32(out, off + ECAM_AT, ecam);
    let ghost s4 = out@;
    finish(out, off, off + SSDT_LEN);
    proof {
        let t = out@.subrange(off as int, off + SSDT_LEN);
        assert forall|i: int| 0 <= i < SSDT_LEN && !(4 <= i < 8) && i != 9 implies #[trigger] t[i]
            == spec::expected(segment, ecam, window)[i] by {
            assert(t[i] == out@[off + i]);
            assert(s0[off + i] == TEMPLATE@[i]);
            if SEGMENT_AT <= i < SEGMENT_AT + 2 {
                assert(s1[off + i] == s1.subrange(off + SEGMENT_AT, off + SEGMENT_AT + 2)[i
                    - SEGMENT_AT]);
            } else if WINDOW_MIN_AT <= i < WINDOW_MIN_AT + 8 {
                assert(s2[off + i] == s2.subrange(off + WINDOW_MIN_AT, off + WINDOW_MIN_AT + 8)[i
                    - WINDOW_MIN_AT]);
            } else if WINDOW_MAX_AT <= i < WINDOW_MAX_AT + 8 {
                assert(s3[off + i] == s3.subrange(off + WINDOW_MAX_AT, off + WINDOW_MAX_AT + 8)[i
                    - WINDOW_MAX_AT]);
            } else if ECAM_AT <= i < ECAM_AT + 4 {
                assert(s4[off + i] == s4.subrange(off + ECAM_AT, off + ECAM_AT + 4)[i - ECAM_AT]);
            }
        }
    }
}

} // verus!
