// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers as the `APIC` state of `GetVpState` reports them (docs/abi.md, "Stage B"):
//! TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`, 44 dwords, the layout of Hyper-V's saved local APIC
//! state.

use vstd::prelude::*;

use super::Registers;
use crate::regs::Reg;

#[cfg(verus_only)]
use hv_hwspec::lapic::access::read_allows;
#[cfg(verus_only)]
use hv_hwspec::lapic::regs::Reg as Model;
#[cfg(verus_only)]
use spec::state_allows;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The dwords of the `APIC` state.
pub const STATE_DWORDS: usize = 44;

impl Registers {
    /// The `APIC` state of the registers, in x2APIC mode (if `x2apic`) or in xAPIC mode, with
    /// IRR bit 2 set for a pending NMI (`nmi`), which vectors below 16 leave free, as Hyper-V's
    /// saved state has it.
    pub fn state(&self, x2apic: bool, nmi: bool) -> (s: [u32; STATE_DWORDS])
        ensures
            state_allows(self@, x2apic, nmi, s@),
    {
        let mut s = [0u32;STATE_DWORDS];
        let mut k: u8 = 0;
        while k < 8
            invariant
                k <= 8,
                forall|j: int|
                    5 <= j < 5 + k ==> read_allows(
                        self@,
                        Model::Isr((j - 5) as u8),
                        x2apic,
                        (#[trigger] s@[j]) as u64,
                    ),
                forall|j: int|
                    13 <= j < 13 + k ==> read_allows(
                        self@,
                        Model::Tmr((j - 13) as u8),
                        x2apic,
                        (#[trigger] s@[j]) as u64,
                    ),
                forall|j: int|
                    21 <= j < 21 + k ==> read_allows(
                        self@,
                        Model::Irr((j - 21) as u8),
                        x2apic,
                        (#[trigger] s@[j]) as u64,
                    ),
            decreases 8 - k,
        {
            s[5 + k as usize] = self.read32(Reg::Isr(k), x2apic);
            s[13 + k as usize] = self.read32(Reg::Tmr(k), x2apic);
            s[21 + k as usize] = self.read32(Reg::Irr(k), x2apic);
            k += 1;
        }
        let irr = s[21];
        if nmi {
            s[21] = irr | 4;
        }
        s[0] = self.read32(Reg::Id, x2apic);
        s[1] = self.read32(Reg::Version, x2apic);
        s[2] = self.read32(Reg::Ldr, x2apic);
        s[3] = if x2apic {
            0
        } else {
            self.dfr | 0x0fff_ffff
        };
        s[4] = self.read32(Reg::Svr, x2apic);
        s[29] = self.read32(Reg::Esr, x2apic);
        s[30] = (self.icr >> 32u64) as u32;
        s[31] = if x2apic {
            self.icr as u32
        } else {
            (self.icr & 0xffff_efff) as u32
        };
        s[32] = self.lvt[0];
        s[33] = self.lvt[1];
        s[34] = self.lvt[2];
        s[35] = self.lvt[3];
        s[36] = self.lvt[4];
        s[37] = self.lvt[5];
        s[38] = 0;
        s[39] = self.errors();
        s[40] = 0;
        s[41] = 0;
        s[42] = 0;
        s[43] = 0;
        assert(read_allows(self@, Model::Irr(0), x2apic, irr as u64));
        s
    }
}

} // verus!
