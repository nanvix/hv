// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the control requirements give the VMCSs that hv builds.

use hv_hwspec::vmx::caps::allowed_settings;
use hv_hwspec::vmx::controls::{
    ENTRY_MODELED, EXIT_MODELED, PIN_MODELED, PROC1_MODELED, PROC2_MODELED,
};
use vstd::prelude::*;

use super::*;

verus! {

/// Every element of `s` pushed with `b` holds exactly when every element of `s` does and `b`
/// does (`LargeLeaves::add`).
pub(crate) proof fn lemma_every_push(s: Seq<bool>, b: bool)
    ensures
        spec::every(s.push(b)) == (spec::every(s) && b),
{
    let t = s.push(b);
    if spec::every(t) {
        assert(t[s.len() as int] == b);
        assert forall|i: int| 0 <= i < s.len() implies s[i] by {
            assert(t[i] == s[i]);
        }
    }
    if spec::every(s) && b {
        assert forall|i: int| 0 <= i < t.len() implies t[i] by {
            if i < s.len() {
                assert(t[i] == s[i]);
            } else {
                assert(t[i] == b);
            }
        }
    }
}

/// Discovery counts no IA32_DEBUGCTL bit as supported but LBR, BTF, and the freezes, whatever hv's
/// tries found (`discover`).
pub(crate) proof fn lemma_debugctl(freezes: u64)
    ensures
        (DEBUGCTL_SUPPORTED | (freezes & DEBUGCTL_FREEZES)) & !(DEBUGCTL_SUPPORTED
            | DEBUGCTL_FREEZES) == 0,
{
    assert((0x3u64 | (freezes & 0x4800u64)) & !(0x3u64 | 0x4800u64) == 0) by (bit_vector);
}

/// Narrowing a set of those bits leaves one (`Caps::narrow_debugctl`).
pub(crate) proof fn lemma_narrowed_bits(bits: u64, shared: u64)
    requires
        bits & !(DEBUGCTL_SUPPORTED | DEBUGCTL_FREEZES) == 0,
    ensures
        bits & shared & !(DEBUGCTL_SUPPORTED | DEBUGCTL_FREEZES) == 0,
{
    assert(bits & shared & !(0x3u64 | 0x4800u64) == 0) by (bit_vector)
        requires
            bits & !(0x3u64 | 0x4800u64) == 0,
    ;
}

/// CPUs whose capabilities are the same but for the IA32_DEBUGCTL bits (`Caps::same_entry_caps`)
/// have the same ones once each has narrowed its own to `shared`, if both take every bit in it: the
/// entry capabilities that hv-virt wants to be one on every CPU (`Processor::EntryCaps`).
pub proof fn lemma_narrowed(a: VmxCaps, b: VmxCaps, shared: u64)
    requires
        spec::with_debugctl(a, 0) == spec::with_debugctl(b, 0),
        shared & !a.debugctl_supported == 0,
        shared & !b.debugctl_supported == 0,
    ensures
        spec::narrowed(a, shared) == spec::narrowed(b, shared),
        spec::narrowed(a, shared).debugctl_supported == shared,
{
    let (x, y) = (a.debugctl_supported, b.debugctl_supported);
    assert(x & shared == shared && y & shared == shared) by (bit_vector)
        requires
            shared & !x == 0,
            shared & !y == 0,
    ;
    assert(spec::narrowed(a, shared) == spec::with_debugctl(spec::with_debugctl(a, 0), shared));
    assert(spec::narrowed(b, shared) == spec::with_debugctl(spec::with_debugctl(b, 0), shared));
}

/// The revision identifier fits in 31 bits.
pub(crate) proof fn lemma_revision(basic: u64)
    ensures
        basic & 0x7fff_ffff <= 0x7fff_ffff,
{
    assert(basic & 0x7fff_ffff <= 0x7fff_ffff) by (bit_vector);
}

/// A vector of the controls that `msr` forces on plus any of `used` has an allowed setting, if
/// `msr` meets the requirement on it.
pub(crate) proof fn lemma_controls_allowed(msr: u64, used: u64, forceable: u64, chosen: u64)
    requires
        spec::controls_ok(msr, used, forceable),
        chosen & !used == 0,
        used >> 32 == 0,
    ensures
        allowed_settings(msr, ((msr & 0xffff_ffff) | chosen) as u32),
        ((msr & 0xffff_ffff) | chosen) & !(forceable | used) == 0,
{
    let v = (msr & 0xffff_ffff) | chosen;
    assert(v >> 32 == 0 && (v as u32) as u64 == v) by (bit_vector)
        requires
            v == (msr & 0xffff_ffff) | chosen,
            chosen & !used == 0,
            used >> 32 == 0,
    ;
    assert(msr & 0xffff_ffff & !v == 0 && v & !(msr >> 32) == 0 && v & !(forceable | used) == 0)
        by (bit_vector)
        requires
            v == (msr & 0xffff_ffff) | chosen,
            chosen & !used == 0,
            used & !(msr >> 32) == 0,
            msr & 0xffff_ffff & !(msr >> 32) == 0,
            msr & 0xffff_ffff & !forceable == 0,
    ;
}

/// The controls that hv sets, and the ones a processor may force on, are within hwspec's modeled
/// subsets, so hv's VMCSs stay within the VM-entry model (`controls_modeled`).
pub(crate) proof fn lemma_used_modeled()
    ensures
        (PIN_USED | PIN_FORCEABLE) & !PIN_MODELED == 0,
        (PROC_USED | PROC_FORCEABLE) & !PROC1_MODELED == 0,
        (PROC2_USED | PROC2_NATIVE | PROC2_ENCLS) & !PROC2_MODELED == 0,
        (EXIT_USED | EXIT_FORCEABLE) & !EXIT_MODELED == 0,
        (ENTRY_USED | ENTRY_FORCEABLE) & !ENTRY_MODELED == 0,
        PIN_USED >> 32 == 0 && PROC_USED >> 32 == 0 && PROC2_USED >> 32 == 0,
        EXIT_USED >> 32 == 0 && ENTRY_USED >> 32 == 0,
{
    assert((0x29u64 | 0x3fu64) & !0x7fu64 == 0) by (bit_vector);
    assert((0xb258_0c8cu64 | 0xf600_65f2u64) & !0xffd9_fffeu64 == 0) by (bit_vector);
    assert((0xa2u64 | 0x0410_1008u64 | 0x8000u64) & !0x4619_9ceeu64 == 0) by (bit_vector);
    assert((0x3c_0204u64 | 0x3f_6fffu64) & !0x0fff_efffu64 == 0) by (bit_vector);
    assert((0xc204u64 | 0xd1ffu64) & !0x2_d3ffu64 == 0) by (bit_vector);
    assert(0x29u64 >> 32 == 0 && 0xb258_0c8cu64 >> 32 == 0 && 0xa2u64 >> 32 == 0) by (bit_vector);
    assert(0x3c_0204u64 >> 32 == 0 && 0xc204u64 >> 32 == 0) by (bit_vector);
}

} // verus!
