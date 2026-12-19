// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What CPUID returns to a child's VP (docs/abi.md, "Policy"; hv-spec's `exit::cpuid_result`).
//! The VP's CPUID table gives the results: its entry for the leaf and subleaf, or else for the
//! leaf and any subleaf, or zeros. The bits that follow the VP's registers then change as a
//! processor sets them (hv-spec's `abi::cpuid::dynamic`): CPUID.01H:ECX.OSXSAVE follows
//! CR4.OSXSAVE, CPUID.(07H,0):ECX.OSPKE follows CR4.PKE, and leaf 0Dh's EBX is the size of the
//! XSAVE area for the VP's XCR0 (subleaf 0, the standard format), and for its XCR0 and IA32_XSS
//! where its results report XSAVEC or XSAVES (subleaf 1, the compacted format), in the CPUs'
//! XSAVE layout (`Blocks::cpuid`).

use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

#[cfg(verus_only)]
use vstd::bits::lemma_u64_shr_is_div;

#[cfg(verus_only)]
use hv_abi_verus::register::register_name as name;
#[cfg(verus_only)]
use hv_partition::ports::spec::cpuid_of;
#[cfg(verus_only)]
use hv_spec::abi::cpuid::dynamic;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::known_register;
#[cfg(verus_only)]
use hv_spec::abi::xsave::{area_end, area_size, standard_end, standard_size, table_result};
#[cfg(verus_only)]
use hv_spec::abi::{field, reg, reg_value};
#[cfg(verus_only)]
use hv_spec::exit::{cpuid_dynamic, cpuid_result};
#[cfg(verus_only)]
use hv_spec::prim::{ROOT, Regs, VpRef};
#[cfg(verus_only)]
use hv_spec::state::{CpuidKey, Event, State};
use hv_virt::block::ControlBlock;
use hv_virt::guest::Reg;

use crate::directory::Records;
#[cfg(verus_only)]
use crate::record::CPUID_ENTRIES;
#[cfg(verus_only)]
use crate::record::spec::lemma_view;
use crate::record::{CpuidTable, Record};
use crate::vps::blocks::Blocks;
#[cfg(verus_only)]
use crate::vps::regs::spec::value;
#[cfg(verus_only)]
use crate::vps::xsave::proofs::{lemma_align64, lemma_field_bit};

#[cfg(test)]
mod tests;

verus! {

/// CPUID's results `t` as the 32-bit registers that CPUID writes hold them.
pub open spec fn regs32(t: (nat, nat, nat, nat)) -> (nat, nat, nat, nat) {
    (t.0 % 0x1_0000_0000, t.1 % 0x1_0000_0000, t.2 % 0x1_0000_0000, t.3 % 0x1_0000_0000)
}

/// What CPUID leaf `leaf`, subleaf `subleaf`, returns to the child's VP of record `rec`, by the
/// VP's view (`Record::view`): hv-spec's `exit::cpuid_result` for a child, from its CPUID table
/// and its registers.
pub open spec fn child_cpuid<B: ControlBlock>(rec: Record<B>, leaf: nat, subleaf: nat) -> (
    nat,
    nat,
    nat,
    nat,
) {
    let v = rec.view(Set::<Event>::empty());
    regs32(dynamic(table_result(v.cpuid, leaf, subleaf), v.regs, leaf, subleaf))
}

/// For a child's VP `v` in state `s` whose CPUID table and registers are those of record `rec`'s
/// view, `child_cpuid` is hv-spec's `exit::cpuid_result`, in CPUID's 32-bit registers.
pub proof fn lemma_cpuid_result<B: ControlBlock>(
    rec: Record<B>,
    s: State,
    v: VpRef,
    leaf: nat,
    subleaf: nat,
)
    requires
        v.partition != ROOT,
        s.vp(v).cpuid == rec.view(Set::<Event>::empty()).cpuid,
        s.vp(v).regs == rec.view(Set::<Event>::empty()).regs,
    ensures
        child_cpuid(rec, leaf, subleaf) == regs32(cpuid_result(s, v, leaf, subleaf)),
{
    reveal(cpuid_dynamic);
}

/// What CPUID leaf `leaf`, subleaf `subleaf`, returns to the child's VP of record `rec`
/// (`child_cpuid`): EAX, EBX, ECX, and EDX.
pub fn answer<B: ControlBlock, M: Records<Record<B>> + Blocks<B>>(
    rec: &Record<B>,
    leaf: u32,
    subleaf: u32,
) -> (r: [u32; 4])
    requires
        rec.areas::<M>(),
    ensures
        (r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat) == child_cpuid(
            *rec,
            leaf as nat,
            subleaf as nat,
        ),
{
    let table: &CpuidTable = ptr_ref(
        M::exec_page::<CpuidTable>(rec.cpuid),
        Tracked(rec.cpuid_perm.borrow()),
    );
    let mut r = lookup(table, rec.cpuid_len as usize, leaf, subleaf);
    let ghost base = (r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat);
    let ghost v = rec.view(Set::<Event>::empty());
    let (_, owned) = rec.block.cr_ownership();
    let cr4 = owned.visible(rec.block.reg(Reg::Cr4));
    proof {
        assert(base == table_result(v.cpuid, leaf as nat, subleaf as nat));
        lemma_view(*rec, Set::<Event>::empty());
        lemma_registers(*rec, v.regs);
        assert(base.0 % 0x1_0000_0000 == base.0 && base.1 % 0x1_0000_0000 == base.1);
        assert(base.2 % 0x1_0000_0000 == base.2 && base.3 % 0x1_0000_0000 == base.3);
    }
    if leaf == 1 {
        // OSXSAVE, bit 27, follows CR4.OSXSAVE, bit 18.
        let on = cr4 & (1u64 << 18u64) != 0;
        proof {
            lemma_field_bit64(cr4, 18);
            lemma_with_bit(r[2], 27, on);
        }
        r[2] = if on {
            r[2] | (1u32 << 27u32)
        } else {
            r[2] & !(1u32 << 27u32)
        };
    } else if leaf == 7 && subleaf == 0 {
        // OSPKE, bit 4, follows CR4.PKE, bit 22.
        let on = cr4 & (1u64 << 22u64) != 0;
        proof {
            lemma_field_bit64(cr4, 22);
            lemma_with_bit(r[2], 4, on);
        }
        r[2] = if on {
            r[2] | (1u32 << 4u32)
        } else {
            r[2] & !(1u32 << 4u32)
        };
    } else if leaf == 0xd && subleaf == 0 {
        let size = standard_size_of::<B, M>(rec.xcr0);
        proof {
            lemma_low32(size);
        }
        r[1] = size as u32;
    } else if leaf == 0xd && subleaf == 1 {
        proof {
            lemma_field_bit(r[0], 1);
            lemma_field_bit(r[0], 3);
        }
        if r[0] & (1u32 << 1u32) != 0 || r[0] & (1u32 << 3u32) != 0 {
            let size = area_size_of::<B, M>(rec.xcr0 | rec.msrs[6]);
            proof {
                lemma_low32(size);
            }
            r[1] = size as u32;
        }
    }
    r
}

/// The signature of the child's VP of record `rec`, CPUID.01H:EAX, which its CPUID table gives
/// and no register changes (`switch::latch::lemma_signature`): INIT leaves it in EDX
/// (`signal::child::init`).
pub fn signature<B: ControlBlock, M: Records<Record<B>>>(rec: &Record<B>) -> (r: u32)
    requires
        rec.areas::<M>(),
    ensures
        r as nat == table_result(rec.view(Set::<Event>::empty()).cpuid, 1, 0).0,
{
    let table: &CpuidTable = ptr_ref(
        M::exec_page::<CpuidTable>(rec.cpuid),
        Tracked(rec.cpuid_perm.borrow()),
    );
    let r = lookup(table, rec.cpuid_len as usize, 1, 0);
    r[0]
}

/// What the first `n` entries of CPUID table `table` give for leaf `leaf` and subleaf `subleaf`
/// (hv-spec's `xsave::table_result`): the last entry for both, or else the last entry for the
/// leaf and any subleaf, or zeros. A later entry for a key replaces an earlier one (`cpuid_of`).
fn lookup(table: &CpuidTable, n: usize, leaf: u32, subleaf: u32) -> (r: [u32; 4])
    requires
        n <= CPUID_ENTRIES,
    ensures
        (r[0] as nat, r[1] as nat, r[2] as nat, r[3] as nat) == table_result(
            cpuid_of(table@.take(n as int)),
            leaf as nat,
            subleaf as nat,
        ),
{
    let ghost exact = CpuidKey { leaf: leaf as nat, subleaf: Some(subleaf as nat) };
    let ghost any = CpuidKey { leaf: leaf as nat, subleaf: None };
    let mut found: Option<[u32; 4]> = None;
    let mut fallback: Option<[u32; 4]> = None;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n <= CPUID_ENTRIES,
            table@.len() == CPUID_ENTRIES,
            exact == (CpuidKey { leaf: leaf as nat, subleaf: Some(subleaf as nat) }),
            any == (CpuidKey { leaf: leaf as nat, subleaf: None }),
            gives(cpuid_of(table@.take(k as int)), exact, found),
            gives(cpuid_of(table@.take(k as int)), any, fallback),
        decreases n - k,
    {
        let e = table[k];
        let ghost m = cpuid_of(table@.take(k as int));
        let ghost next = cpuid_of(table@.take(k as int + 1));
        proof {
            let s = table@.take(k as int + 1);
            assert(s.drop_last() =~= table@.take(k as int));
            assert(s.last() == table@[k as int]);
            assert(next == m.insert(e@.0, e@.1));
        }
        if e.leaf == leaf {
            if e.significant {
                if e.subleaf == subleaf {
                    found = Some(e.result);
                }
            } else {
                fallback = Some(e.result);
            }
        }
        proof {
            assert((e@.0 == exact) == (e.leaf == leaf && e.significant && e.subleaf == subleaf));
            assert((e@.0 == any) == (e.leaf == leaf && !e.significant));
            assert(e@.1 == (
                e.result[0] as nat,
                e.result[1] as nat,
                e.result[2] as nat,
                e.result[3] as nat,
            ));
            assert(gives(next, exact, found));
            assert(gives(next, any, fallback));
        }
        k += 1;
    }
    let mut r = [0u32;4];
    if let Some(x) = found {
        r = x;
    } else if let Some(x) = fallback {
        r = x;
    }
    r
}

/// Map `m` gives the results `x` for `key` if `x` is some, and has no results for it otherwise.
pub open spec fn gives(
    m: Map<CpuidKey, (nat, nat, nat, nat)>,
    key: CpuidKey,
    x: Option<[u32; 4]>,
) -> bool {
    match x {
        Some(x) => m.contains_key(key) && m[key] == (
            x[0] as nat,
            x[1] as nat,
            x[2] as nat,
            x[3] as nat,
        ),
        None => !m.contains_key(key),
    }
}

/// The size of a standard-format XSAVE area with components `e` (hv-spec's `xsave::standard_size`):
/// the legacy area and the XSAVE header, or the end of the component in `e` that ends last, at its
/// offset and with its size in the CPUs' layout (CPUID leaf 0Dh).
fn standard_size_of<B: ControlBlock, M: Blocks<B>>(e: u64) -> (n: u64)
    ensures
        n as nat == standard_size(e),
{
    let mut end: u64 = 576;
    let mut c: u64 = 2;
    while c <= 62
        invariant
            2 <= c <= 63,
            standard_end(e, c as nat, end as nat) == standard_size(e),
            end < 0x2_0000_0000,
        decreases 63 - c,
    {
        if e & (1u64 << c) != 0 {
            let r = M::cpuid(0xd, c as u32);
            let top = r[1] as u64 + r[0] as u64;
            if top > end {
                end = top;
            }
        }
        c += 1;
    }
    end
}

/// The size of a compacted XSAVE area with components `e` (hv-spec's `xsave::area_size`): the
/// legacy area and the XSAVE header, and then each component from 2 on in `e`, in order, with its
/// size in the CPUs' layout, from an offset aligned to 64 bytes if the layout says so (CPUID leaf
/// 0Dh).
fn area_size_of<B: ControlBlock, M: Blocks<B>>(e: u64) -> (n: u64)
    ensures
        n as nat == area_size(e),
{
    let mut end: u64 = 576;
    let mut c: u64 = 2;
    while c <= 62
        invariant
            2 <= c <= 63,
            area_end(e, c as nat, end as nat) == area_size(e),
            end <= 576 + (c - 2) * 0x1_0000_003f,
        decreases 63 - c,
    {
        if e & (1u64 << c) != 0 {
            let r = M::cpuid(0xd, c as u32);
            let flags = r[2];
            proof {
                assert(((flags as u64) & 2 != 0) == (flags & 2 != 0)) by (bit_vector);
            }
            if flags & 2 != 0 {
                let m = end + 63;
                proof {
                    lemma_align64(end, m);
                }
                end = m & !63u64;
            }
            end += r[0] as u64;
        }
        c += 1;
    }
    end
}

/// The view's registers `regs`, those of record `rec`, give CR4 as the VP reads it, through hv's
/// shadow of the bits that it owns, XCR0 as the record holds it, and IA32_XSS as the record's
/// MSRs do.
proof fn lemma_registers<B: ControlBlock>(rec: Record<B>, regs: Regs)
    requires
        regs == rec.view(Set::<Event>::empty()).regs,
    ensures
        reg_value(regs, reg(name::CR4)) == rec.block.guest().cr4_owned.visible(
            rec.block.guest().reg(Reg::Cr4),
        ) as int,
        reg_value(regs, reg(name::XFEM)) == rec.xcr0 as int,
        reg_value(regs, reg(name::XSS)) == rec.msrs[6] as int,
{
    lemma_view(rec, Set::<Event>::empty());
    assert(known_register(name::CR4.0 as nat));
    assert(known_register(name::XFEM.0 as nat));
    assert(known_register(name::XSS.0 as nat));
    assert(value(rec, name::CR4.0 as nat) == reg_value(regs, name::CR4.0 as nat));
    assert(value(rec, name::XFEM.0 as nat) == reg_value(regs, name::XFEM.0 as nat));
    assert(value(rec, name::XSS.0 as nat) == reg_value(regs, name::XSS.0 as nat));
}

/// Bit `b` of `x` is set exactly where hv-spec's `field` reads 1 for it.
proof fn lemma_field_bit64(x: u64, b: u64)
    requires
        b < 64,
    ensures
        (x & (1u64 << b) != 0) == (field(x as nat, b as nat, 2) == 1),
{
    lemma_u64_shr_is_div(x, b);
    let y = x >> b;
    assert((x & (1u64 << b) != 0) == (y % 2 == 1)) by (bit_vector)
        requires
            y == x >> b,
            b < 64,
    ;
}

/// Setting or clearing bit `b` of a 32-bit CPUID register `x` is what hv-spec's `with_bits` does
/// to it with the 64-bit mask of that bit.
proof fn lemma_with_bit(x: u32, b: u32, on: bool)
    requires
        b < 32,
    ensures
        hv_spec::abi::cpuid::with_bits(x as nat, 1u64 << b, on) == (if on {
            x | (1u32 << b)
        } else {
            x & !(1u32 << b)
        }) as nat,
{
    assert(((x as u64) | (1u64 << (b as u64))) == ((x | (1u32 << b)) as u64)) by (bit_vector)
        requires
            b < 32,
    ;
    assert(((x as u64) & !(1u64 << (b as u64))) == ((x & !(1u32 << b)) as u64)) by (bit_vector)
        requires
            b < 32,
    ;
}

/// A size's low 32 bits, which CPUID's EBX holds.
proof fn lemma_low32(size: u64)
    ensures
        (size as u32) as nat == (size as nat) % 0x1_0000_0000,
{
    assert((size as u32) as u64 == size & 0xffff_ffff) by (bit_vector);
    assert(size & 0xffff_ffff == size % 0x1_0000_0000) by (bit_vector);
}

} // verus!
