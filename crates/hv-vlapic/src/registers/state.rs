// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers as the `APIC` state of `GetVpState` reports them (docs/abi.md, "Stage B"):
//! TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`, 44 dwords, the layout of Hyper-V's saved local APIC
//! state.

use vstd::prelude::*;

use super::Registers;
use crate::fixed::Fixed;
use crate::regs::{Lvt, Reg, VERSION};
use crate::vectors::VectorSet;

#[cfg(verus_only)]
use hv_hwspec::bits::bit;
#[cfg(verus_only)]
use hv_hwspec::lapic::access::read_allows;
#[cfg(verus_only)]
use hv_hwspec::lapic::access::vector_word;
#[cfg(verus_only)]
use hv_hwspec::lapic::regs::Reg as Model;
#[cfg(verus_only)]
use spec::{loaded, lvt_valid, state_allows, state_valid};

#[cfg(verus_keep_ghost)]
pub mod proofs;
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

/// Whether LVT entry `e`'s value `v` is one that the registers can hold (`lvt_valid`).
fn lvt_ok(v: u32, e: Lvt, enabled: bool) -> (r: bool)
    ensures
        r == lvt_valid(v, e@, enabled),
{
    v as u64 & Reg::Lvt(e).reserved_bits() == 0 && (enabled || v & 0x1_0000 != 0)
}

/// The eight words of `s` from `at`.
fn words(s: &[u32; STATE_DWORDS], at: usize) -> (r: [u32; 8])
    requires
        at + 8 <= STATE_DWORDS,
    ensures
        forall|k: int| 0 <= k < 8 ==> #[trigger] r@[k] == s@[at + k],
{
    let mut r = [0u32;8];
    let mut k: usize = 0;
    while k < 8
        invariant
            k <= 8,
            at + 8 <= STATE_DWORDS,
            forall|j: int| 0 <= j < k ==> #[trigger] r@[j] == s@[at + j],
        decreases 8 - k,
    {
        r[k] = s[at + k];
        k += 1;
    }
    r
}

impl Registers {
    /// Whether the registers, in x2APIC mode (if `x2apic`) or in xAPIC mode, can hold `APIC`
    /// state `s` (`state_valid`).
    pub(crate) fn holds(&self, s: &[u32; STATE_DWORDS], x2apic: bool) -> (r: bool)
        ensures
            r == state_valid(self@, x2apic, s@),
    {
        let enabled = s[4] & 0x100 != 0;
        let ids = s[0] == self.read32(Reg::Id, x2apic) && s[1] == VERSION;
        let ldr_dfr = if x2apic {
            s[2] == self.read32(Reg::Ldr, true) && s[3] == 0
        } else {
            s[2] as u64 & Reg::Ldr.reserved_bits() == 0 && s[3] & 0x0fff_ffff == 0x0fff_ffff
        };
        let svr = s[4] as u64 & Reg::Svr.reserved_bits() == 0;
        let vectors = s[5] & 0xffff == 0 && s[13] & 0xffff == 0 && s[21] & 0xfffb == 0;
        let icr = s[31] as u64 & Reg::Icr.reserved_bits() == 0 && (x2apic || (s[31] & 0x1000 == 0
            && s[30] as u64 & Reg::IcrHigh.reserved_bits() == 0));
        let lvt = lvt_ok(s[32], Lvt::Timer, enabled) && lvt_ok(s[33], Lvt::Thermal, enabled)
            && lvt_ok(s[34], Lvt::Perf, enabled) && lvt_ok(s[35], Lvt::Lint0, enabled) && lvt_ok(
            s[36],
            Lvt::Lint1,
            enabled,
        ) && lvt_ok(s[37], Lvt::Error, enabled);
        let zeros = s[38] == 0 && s[40] == 0 && s[41] == 0 && s[42] == 0 && s[43] == 0;
        let esr = s[29] & 0xffff_ff00 == 0 && s[39] & 0xffff_ff00 == 0;
        ids && ldr_dfr && svr && vectors && esr && icr && lvt && zeros
    }

    /// Loads `APIC` state `s`, which the registers can hold, and returns whether IRR bit 2 holds a
    /// pending NMI.
    fn load(&mut self, s: &[u32; STATE_DWORDS], x2apic: bool) -> (nmi: bool)
        requires
            state_valid(old(self)@, x2apic, s@),
        ensures
            state_allows(final(self)@, x2apic, nmi, s@),
            final(self)@.x2apic_id == old(self)@.x2apic_id,
            final(self)@.xapic_id == old(self)@.xapic_id,
            final(self)@.ints.tpr == old(self)@.ints.tpr,
            x2apic ==> final(self)@.ldr == old(self)@.ldr,
            x2apic ==> final(self)@.dfr == old(self)@.dfr,
            !x2apic ==> final(self)@.dfr == s@[3] & 0xf000_0000,
            final(self)@ == loaded(old(self)@, x2apic, s@),
    {
        let nmi = s[21] & 4 != 0;
        let isr_words = words(s, 5);
        let tmr_words = words(s, 13);
        let isr = VectorSet::from_words(&isr_words);
        let tmr = VectorSet::from_words(&tmr_words);
        let ghost (isr_view, tmr_view) = (isr@, tmr@);
        let mut irr_words = words(s, 21);
        irr_words[0] = s[21] & !4u32;
        let irr = VectorSet::from_words(&irr_words);
        let ghost irr_view = irr@;
        let tpr = self.fixed.tpr();
        self.fixed = Fixed::from_parts(irr, isr, tmr, tpr, s[4], s[39]);
        self.esr = s[29];
        if !x2apic {
            self.ldr = s[2];
            self.dfr = s[3] & 0xf000_0000;
        }
        self.icr = (s[30] as u64) << 32u64 | s[31] as u64;
        self.lvt = [s[32], s[33], s[34], s[35], s[36], s[37]];
        proof {
            let (lo, hi, d, w) = (s[31], s[30], s[3], s[21]);
            assert(((hi as u64) << 32u64 | lo as u64) >> 32u64 == hi as u64) by (bit_vector);
            assert((((hi as u64) << 32u64 | lo as u64) as u32) == lo) by (bit_vector);
            assert(lo & 0x1000 == 0 ==> ((((hi as u64) << 32u64 | lo as u64) & 0xffff_efff) as u32)
                == lo) by (bit_vector);
            assert(d & 0x0fff_ffff == 0x0fff_ffff ==> (d & 0xf000_0000) | 0x0fff_ffff == d)
                by (bit_vector);
            assert(w == if w & 4 != 0 {
                (w & !4u32) | 4
            } else {
                w & !4u32
            }) by (bit_vector);
            assert forall|j: int| 5 <= j < 13 implies read_allows(
                self@,
                Model::Isr((j - 5) as u8),
                x2apic,
                (#[trigger] s@[j]) as u64,
            ) by {
                let k = (j - 5) as u8;
                assert(k as int == j - 5);
                assert(vector_word(isr_view, k, isr_words@[k as int] as u64));
            }
            assert forall|j: int| 13 <= j < 21 implies read_allows(
                self@,
                Model::Tmr((j - 13) as u8),
                x2apic,
                (#[trigger] s@[j]) as u64,
            ) by {
                let k = (j - 13) as u8;
                assert(k as int == j - 13);
                assert(vector_word(tmr_view, k, tmr_words@[k as int] as u64));
            }
            assert forall|j: int| 22 <= j < 29 implies read_allows(
                self@,
                Model::Irr((j - 21) as u8),
                x2apic,
                (#[trigger] s@[j]) as u64,
            ) by {
                let k = (j - 21) as u8;
                assert(k as int == j - 21);
                assert(vector_word(irr_view, k, irr_words@[k as int] as u64));
            }
            assert(vector_word(irr_view, 0u8, irr_words@[0] as u64));
            assert(irr_words@[0] == w & !4u32);
            assert(read_allows(self@, Model::Irr(0), x2apic, (w & !4u32) as u64));
            let v = w & !4u32;
            assert(read_allows(self@, Model::Irr(0), x2apic, v as u64) && s@[21] == if nmi {
                v | 4
            } else {
                v
            });
            let l = loaded(old(self)@, x2apic, s@);
            assert(self@.ints.isr =~= l.ints.isr) by {
                assert forall|x: int| 0 <= x < 256 implies #[trigger] self@.ints.isr[x]
                    == l.ints.isr[x] by {
                    assert(isr_words@[x / 32] == s@[5 + x / 32]);
                }
            }
            assert(self@.ints.tmr =~= l.ints.tmr) by {
                assert forall|x: int| 0 <= x < 256 implies #[trigger] self@.ints.tmr[x]
                    == l.ints.tmr[x] by {
                    assert(tmr_words@[x / 32] == s@[13 + x / 32]);
                }
            }
            assert(self@.ints.irr =~= l.ints.irr) by {
                assert forall|x: int| 0 <= x < 256 implies #[trigger] self@.ints.irr[x]
                    == l.ints.irr[x] by {
                    if x < 32 {
                        let j = x as u64;
                        assert(bit((w & !4u32) as u64, j) == (j != 2 && bit(w as u64, j)))
                            by (bit_vector)
                            requires
                                j < 32,
                        ;
                    } else {
                        assert(irr_words@[x / 32] == s@[21 + x / 32]);
                    }
                }
            }
            assert(self@.lvt =~= l.lvt);
            assert(self@.ints == l.ints);
            assert(self@ == l);
        }
        nmi
    }

    /// Sets the registers from `APIC` state `s`, in x2APIC mode (if `x2apic`) or in xAPIC mode,
    /// if they can hold it (`state_valid`), and returns whether IRR bit 2 holds a pending NMI:
    /// the registers then report `s` (`state_allows`). Otherwise it returns `None`, and nothing
    /// changes. The state doesn't hold the IDs, the version, or the TPR, so they stay, and so do
    /// the LDR and the DFR in x2APIC mode, which has neither.
    pub fn set_state(&mut self, s: &[u32; STATE_DWORDS], x2apic: bool) -> (r: Option<bool>)
        ensures
            r is Some <==> state_valid(old(self)@, x2apic, s@),
            r is None ==> final(self)@ == old(self)@,
            r matches Some(nmi) ==> {
                &&& state_allows(final(self)@, x2apic, nmi, s@)
                &&& final(self)@.x2apic_id == old(self)@.x2apic_id
                &&& final(self)@.xapic_id == old(self)@.xapic_id
                &&& final(self)@.ints.tpr == old(self)@.ints.tpr
                &&& x2apic ==> final(self)@.ldr == old(self)@.ldr
                &&& x2apic ==> final(self)@.dfr == old(self)@.dfr
                &&& !x2apic ==> final(self)@.dfr == s@[3] & 0xf000_0000
                &&& final(self)@ == loaded(old(self)@, x2apic, s@)
            },
    {
        if !self.holds(s, x2apic) {
            return None;
        }
        Some(self.load(s, x2apic))
    }
}

/// Whether states `a` and `b` are the same.
pub fn same_state(a: &[u32; STATE_DWORDS], b: &[u32; STATE_DWORDS]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    let mut i: usize = 0;
    while i < STATE_DWORDS
        invariant
            i <= STATE_DWORDS,
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases STATE_DWORDS - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

} // verus!
