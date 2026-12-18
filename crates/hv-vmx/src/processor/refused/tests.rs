// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use std::string::ToString;

use super::{Refusal, Refused};
use crate::run;

/// An EPT violation's exit (reason 48) at guest-linear address FFFF_FFFF_8100_1000, whose
/// delivery of #PF (vector 14, with an error code) it interrupted.
fn refused(why: Refusal, instruction_info: Option<u32>) -> Refused {
    Refused {
        why,
        exit: run::Exit {
            reason: 48,
            qualification: 0x182,
            instruction_length: 3,
            interruption_info: 0,
            interruption_error_code: 0,
            idt_vectoring_info: 0x8000_0b0e,
            idt_vectoring_error_code: 0x2,
            guest_physical: 0xfee0_0030,
            guest_linear: 0xffff_ffff_8100_1000,
        },
        instruction_info,
    }
}

#[test]
fn the_line_gives_the_exits_fields_and_why_the_entry_ended_with_it() {
    assert_eq!(
        refused(Refusal::Reported, Some(0x10)).to_string(),
        "unsupported exit reason 0x30, qualification 0x182, instruction length 3, instruction \
         information 0x10, interruption information 0x0 (error code 0x0), IDT-vectoring \
         information 0x80000b0e (error code 0x2), guest-linear address 0xffffffff81001000, \
         guest-physical address 0xfee00030: the decoder reported the exit as unsupported"
    );
    assert!(refused(Refusal::Cr, Some(0)).to_string().ends_with(
        ": the exit is a CR access that the block's controls say doesn't exit, or a CR0 access \
         outside CPL 0 or in virtual-8086 mode"
    ));
}

#[test]
fn a_put_back_exits_line_says_so_and_an_unread_instruction_information_shows() {
    let line = refused(Refusal::PutBack, None).to_string();
    assert!(line.contains(", instruction information unread, interruption information "));
    assert!(line.ends_with(
        ": the entry put back the state from before it: the state that the exit saved isn't \
         canonical, fails the entry checks, or breaks what a child's run keeps"
    ));
}
