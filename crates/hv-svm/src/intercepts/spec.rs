// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a VMCB's intercept vectors intercept of hv-virt's intercepts (Table B-1), and the vectors
//! that the backend builds from them.

use hv_hwspec::bits::bit;
use hv_hwspec::svm::exit::{
    VMEXIT_INIT, VMEXIT_INTR, VMEXIT_IOIO, VMEXIT_MSR, VMEXIT_NMI, VMEXIT_SHUTDOWN, VMEXIT_SMI,
    intercepted,
};
use hv_hwspec::svm::intercepts::{
    Instruction, Outcome, exception_exits, instruction_code, instruction_outcome, pause_may_exit,
    tlbi_outcome,
};
use hv_hwspec::svm::vmcb::Control;
use hv_virt::caps::Intercepts;
use hv_virt::guest::Owned;
use vstd::prelude::*;

use super::*;
use crate::view::MP_TS;

verus! {

/// `bits` if `on`, and 0 if not.
pub open spec fn flag(on: bool, bits: u32) -> u32 {
    if on {
        bits
    } else {
        0
    }
}

/// The vectors that intercept what `x` does, and what every VMCB intercepts on a CPU that has
/// INVLPGB if `invlpgb`, and on one that doesn't if not (`Vectors::of`).
pub open spec fn vectors(x: Intercepts, invlpgb: bool) -> Vectors {
    let interrupts = flag(x.external_interrupt, INTR) | flag(x.nmi, NMI);
    let instructions = flag(x.rdpmc, RDPMC) | flag(x.pause, PAUSE) | flag(x.hlt, HLT);
    let idle = flag(x.monitor, MONITOR) | flag(x.mwait, MWAIT);
    Vectors {
        cr: flag(x.cr8, CR8_READ | CR8_WRITE),
        dr: 0,
        exceptions: x.exceptions & !RESERVED_VECTORS,
        misc1: ALWAYS3 | interrupts | instructions,
        misc2: ALWAYS4 | flag(x.wbinvd, WBINVD) | idle,
        misc3: flag(invlpgb, INVLPGB),
    }
}

/// What vectors `v` intercept of hv-virt's intercepts, each by its bits in Table B-1: CR8's
/// accesses if both its read and its write intercepts are on, and the exceptions by vector.
pub open spec fn intercepts(v: Vectors) -> Intercepts {
    Intercepts {
        external_interrupt: v.misc1 & INTR != 0,
        nmi: v.misc1 & NMI != 0,
        hlt: v.misc1 & HLT != 0,
        mwait: v.misc2 & MWAIT != 0,
        monitor: v.misc2 & MONITOR != 0,
        pause: v.misc1 & PAUSE != 0,
        wbinvd: v.misc2 & WBINVD != 0,
        rdpmc: v.misc1 & RDPMC != 0,
        cr8: v.cr & CR8_READ != 0 && v.cr & CR8_WRITE != 0,
        exceptions: v.exceptions,
    }
}

/// Vectors `v` intercept what every VMCB intercepts (`ALWAYS3`, `ALWAYS4`), VMRUN among them, and
/// INVLPGB on a CPU that has it (`invlpgb`).
pub open spec fn always(v: Vectors, invlpgb: bool) -> bool {
    &&& v.misc1 & ALWAYS3 == ALWAYS3
    &&& v.misc2 & ALWAYS4 == ALWAYS4
    &&& invlpgb ==> v.misc3 & INVLPGB == INVLPGB
}

/// Instruction `i` exits in a guest with controls `c`, with its own code, by hv-hwspec's model of
/// what a VMCB's intercepts catch.
pub open spec fn exits(c: Control, i: Instruction) -> bool {
    instruction_outcome(c, i) == Outcome::Exits(instruction_code(i))
}

/// Instruction `i` exits in a guest with controls `c`, with its own code, if `on`, and runs natively
/// if not, by hv-hwspec's model: an MWAIT doesn't exit with its conditional intercept's code either.
pub open spec fn exits_if(c: Control, i: Instruction, on: bool) -> bool {
    instruction_outcome(c, i) == if on {
        Outcome::Exits(instruction_code(i))
    } else {
        Outcome::Native
    }
}

/// Of hv-virt's intercepts, a guest with controls `c` exits by exactly those of `x`, by hv-hwspec's
/// model (`svm::intercepts`, `svm::exit`). Exception vector 2 stands for no exception, and an NMI
/// exits by `x.nmi`; vector 9 has no intercept, and processors no longer raise it. A PAUSE may exit
/// exactly where `x.pause` says, and each one does then, unless the VMCB has a PAUSE filter count,
/// which no code of hv's sets.
pub open spec fn exits_by(c: Control, x: Intercepts) -> bool {
    &&& intercepted(c, VMEXIT_INTR) == x.external_interrupt
    &&& intercepted(c, VMEXIT_NMI) == x.nmi
    &&& exits_if(c, Instruction::Hlt, x.hlt)
    &&& forall|armed: bool| #[trigger] exits_if(c, Instruction::Mwait { armed }, x.mwait)
    &&& exits_if(c, Instruction::Monitor, x.monitor)
    &&& pause_may_exit(c) == x.pause
    &&& exits_if(c, Instruction::Wbinvd, x.wbinvd)
    &&& exits_if(c, Instruction::Rdpmc, x.rdpmc)
    &&& exits_if(c, Instruction::CrRead { n: 8 }, x.cr8)
    &&& forall|other: bool| #[trigger]
        exits_if(c, Instruction::CrWrite { n: 8, clts: false, lmsw: false, other }, x.cr8)
    &&& forall|v: u64|
        v < 32 && v != 2 && v != 9 ==> #[trigger] exception_exits(c, v, false) == bit(
            x.exceptions as u64,
            v,
        )
}

/// A guest with controls `c` exits by what every VMCB intercepts (`ALWAYS3`, `ALWAYS4`), and by
/// INVLPGB on a CPU that has it (`invlpgb`), by hv-hwspec's model: port I/O and MSR accesses where
/// the permission maps say, SMIs (unless HWCR.SMMLOCK has the processor ignore that intercept,
/// §15.13.3), physical INITs, shutdown events, and the instructions that no guest of hv's may run.
pub open spec fn always_exits(c: Control, invlpgb: bool) -> bool {
    &&& intercepted(c, VMEXIT_IOIO) && intercepted(c, VMEXIT_MSR)
    &&& intercepted(c, VMEXIT_SMI) && intercepted(c, VMEXIT_INIT) && intercepted(c, VMEXIT_SHUTDOWN)
    &&& exits(c, Instruction::Cpuid) && exits(c, Instruction::Invd) && exits(c, Instruction::Xsetbv)
    &&& exits(c, Instruction::Icebp) && exits(c, Instruction::Rdpru)
    &&& exits(c, Instruction::Vmrun) && exits(c, Instruction::Vmmcall)
    &&& exits(c, Instruction::Vmload) && exits(c, Instruction::Vmsave)
    &&& exits(c, Instruction::Stgi) && exits(c, Instruction::Clgi)
    &&& exits(c, Instruction::Skinit) && exits(c, Instruction::Invlpga)
    &&& forall|tlbi_ctl: bool| #[trigger]
        tlbi_outcome(c, false, invlpgb, tlbi_ctl) != Outcome::Native
}

/// The guest's write of CR`n`, 0 or 4, is caught by controls `c`, by hv-hwspec's model: a MOV, or
/// for CR0 CLTS (`clts`) or LMSW (`lmsw`), which changes a CR0 bit other than MP and TS if `other`.
pub open spec fn write_caught(c: Control, n: u64, clts: bool, lmsw: bool, other: bool) -> bool {
    instruction_outcome(c, Instruction::CrWrite { n, clts, lmsw, other }) is Exits
}

/// A guest with controls `c`, whose CR0 and CR4 hold `v0` and `v4`, exits, by hv-hwspec's model, at
/// every access to them that hv must see to own the bits `cr0` and `cr4`: at the writes that exit by
/// hv-virt's `Owned`, and at the reads of a register that holds other than what the guest reads. A
/// write's operand stands for what the register becomes, so `cr0` has none of CR0's bits that no
/// write changes, ET and the reserved ones.
pub open spec fn owned_exits(c: Control, cr0: Owned, cr4: Owned, v0: u64, v4: u64) -> bool {
    &&& forall|value: u64| #[trigger]
        cr0.write_exits(value) ==> write_caught(c, 0, false, false, (value ^ v0) & !MP_TS != 0)
    &&& forall|source: u16, other: bool|
        #![trigger cr0.lmsw_exits(source), write_caught(c, 0, false, true, other)]
        cr0.lmsw_exits(source) ==> write_caught(c, 0, false, true, other)
    &&& cr0.clts_exits() ==> write_caught(c, 0, true, false, false)
    &&& forall|value: u64, other: bool|
        #![trigger cr4.write_exits(value), write_caught(c, 4, false, false, other)]
        cr4.write_exits(value) ==> write_caught(c, 4, false, false, other)
    &&& cr0.visible(v0) != v0 ==> exits(c, Instruction::CrRead { n: 0 })
    &&& cr4.visible(v4) != v4 ==> exits(c, Instruction::CrRead { n: 4 })
}

} // verus!
