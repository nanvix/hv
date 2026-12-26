// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The debug-address registers DR0 to DR3 and the debug-status register DR6 (SDM Vol. 3B
//! §20.2.1 and §20.2.3). No VM transition loads or saves them, so hv switches them between its
//! guests in software. DR7 is a VMCS field, and a VM exit sets it to 400H (SDM Vol. 3C §30.5.1),
//! which enables no breakpoint: the guests' addresses in DR0 to DR3 arm nothing while hv runs. hv
//! writes DR7 only to test its #DB handler.
//!
//! The wrappers are in [`crate::hardware`], with every other privileged instruction's and the
//! model of what each one does. Only the files that docs/TRUSTED.md lists may use `write_dr`,
//! `write_dr6`, and `general_detect_write_dr0` ("Restricted names"), so this module doesn't
//! re-export them.

pub use crate::hardware::{
    DR7_GD, DR7_RESET, general_detect_read_dr0, read_dr, read_dr6, write_dr7,
};
