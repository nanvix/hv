// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The intercepted instructions (V8e; docs/architecture/svm-control-blocks.md, "Exits"): the exits
//! that V8d leaves to the run path (`exits::decode::spec::fetched`), and INT3's and INTO's #BP and
//! #OF, whose bytes the run path fetches at the guest's RIP. Without next-RIP and decode assists,
//! the backend decodes each instruction itself (`crate::decode`), and takes it only as the kind of
//! instruction that the exit code names (`spec::kind`). Then:
//! - a LOCK that the instruction can't take raises #UD, which SVM's intercepts can come before
//!   (hv-hwspec's `intercepts::lock_may_exit`);
//! - the control-register accesses, RDMSR and WRMSR, and VMMCALL go to their hooks (`cr`, `msr`,
//!   and `vmmcall`), with their lengths, and SMSW's operand size;
//! - CPUID, HLT, PAUSE, INVD, WBINVD and WBNOINVD, RDPMC, MONITOR, MWAIT, and XSETBV are the
//!   interface's exits, with their lengths. MONITORX and MWAITX raise #UD, since hv hides them.
//!   XSETBV first makes the checks that VMX makes before its exit, and that SVM's intercept comes
//!   before (`intercepts::privilege_may_exit`): #UD with CR4.OSXSAVE clear, and #GP(0) above CPL 0
//!   or in virtual-8086 mode;
//! - INT3's and INTO's exits are their software exceptions, with their lengths;
//! - ICEBP, which every block intercepts, is INT1's #DB exit where the block intercepts #DB, as VMX
//!   reports it, and elsewhere the #DB that hv delivers itself, past the instruction.
//!
//! Anything else is unsupported: bytes that encode none of the model's instructions, or an
//! instruction other than the exit code names.

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
