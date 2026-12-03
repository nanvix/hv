// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The local APIC's registers across power-up or reset, INIT, and changes of mode (SDM Vol. 3A
//! §13.4.3, §13.4.7.1, §13.4.7.3, §13.12.2, §13.12.5.1, and Figure 13-27): what each register
//! holds after power-up or reset, which registers an INIT keeps, which a change of
//! IA32_APIC_BASE's mode keeps, and which interface each mode offers. `msr::apic_base_write_faults`
//! says which changes fault, and the timer model, the timer registers.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::lapic::access::{Apic, LVT_MASK};
#[cfg(verus_only)]
use crate::lapic::{Lapic, lapic_wf};
#[cfg(verus_only)]
use crate::msr::ApicMode;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// Whether `a` holds one flag per vector in each vector register and seven LVT entries, as every
/// local APIC's registers do.
pub open spec fn apic_wf(a: Apic) -> bool {
    lapic_wf(a.ints) && a.lvt.len() == 7
}

/// The registers after power-up or reset of the local APIC with x2APIC ID `id` and version
/// register `version`, which is then in xAPIC mode (§13.4.7.1, §13.12.5.1): the xAPIC ID is the
/// x2APIC ID's bits 7:0; the IRR, ISR, TMR, TPR, ESR, LDR, and ICR are 0; the SVR is FFH, which
/// leaves the APIC software-disabled; the DFR reads all ones; and every LVT entry is masked.
pub open spec fn power_up(id: u32, version: u32) -> Apic {
    Apic {
        x2apic_id: id,
        xapic_id: id as u8,
        version,
        ints: Lapic {
            irr: Seq::new(256, |_v: int| false),
            isr: Seq::new(256, |_v: int| false),
            tmr: Seq::new(256, |_v: int| false),
            tpr: 0,
            svr: 0xff,
            errors: 0,
        },
        esr: 0,
        ldr: 0,
        dfr: 0xf000_0000,
        icr: 0,
        lvt: Seq::new(7, |_i: int| LVT_MASK),
    }
}

/// The registers after an INIT, which leaves the APIC in its mode (§13.4.7.3, §13.12.5.1): the
/// local APIC ID register keeps its value, the xAPIC ID in xAPIC mode and the x2APIC ID in
/// x2APIC mode, and every other register takes its power-up value.
pub open spec fn init(a: Apic) -> Apic {
    Apic { xapic_id: a.xapic_id, ..power_up(a.x2apic_id, a.version) }
}

/// Whether MSR `msr` is in the range that the x2APIC registers own, 800H to BFFH (§13.12.1.2).
pub open spec fn apic_msr(msr: u32) -> bool {
    0x800 <= msr < 0xc00
}

/// Whether the APIC takes RDMSR and WRMSR of its MSRs (`apic_msr`) in mode `mode`: only in x2APIC
/// mode, and in the other modes they raise #GP (§13.12.2, Table 13-7).
pub open spec fn msr_interface(mode: ApicMode) -> bool {
    mode is X2Apic
}

/// Whether the APIC takes accesses to its xAPIC page in mode `mode`: only in xAPIC mode. In x2APIC
/// mode an access behaves as it does with the APIC globally disabled, and then the page isn't the
/// APIC's (§13.4.3, §13.12.2, Table 13-7).
pub open spec fn page_interface(mode: ApicMode) -> bool {
    mode is XApic
}

/// Whether a write to IA32_APIC_BASE that doesn't fault may take the registers from `pre` to
/// `post` as it changes the mode from `from` to `to` (§13.4.3, §13.12.5.1). The x2APIC ID and the
/// version stay, and:
/// - Within a mode, nothing changes.
/// - From xAPIC to x2APIC mode, every register keeps its value but these, which aren't preserved:
///   the LDR, which x2APIC mode derives from the x2APIC ID; the xAPIC ID, which an ID write may
///   have set; and ICR bits 63:32.
/// - Otherwise, to or from the disabled state, the xAPIC ID stays and the other registers aren't
///   preserved: the SDM keeps only the IDs across these transitions, and says that disabling an
///   xAPIC may lose its prior initialization.
pub open spec fn transition_allows(pre: Apic, from: ApicMode, to: ApicMode, post: Apic) -> bool {
    &&& apic_wf(post)
    &&& post.x2apic_id == pre.x2apic_id
    &&& post.version == pre.version
    &&& if from == to {
        post == pre
    } else if from is XApic && to is X2Apic {
        post == Apic {
            xapic_id: post.xapic_id,
            ldr: post.ldr,
            icr: (pre.icr & mask(31, 0)) | (post.icr & mask(63, 32)),
            ..pre
        }
    } else {
        post.xapic_id == pre.xapic_id
    }
}

} // verus!
