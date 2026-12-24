// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas that TranslateGva's walk gives hv-spec's `translate::walk` through the words that its
//! memo read.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_guest::memo::{Memo, read_by};
use hv_guest::memory::GpaReader;
use hv_guest::translate::spec::linear_reads;
use hv_hwspec::bits::{bit, mask};
use hv_hwspec::linear::{self, LinearRegs};
use hv_hwspec::pae::PaeMode;
use hv_hwspec::paging;
use hv_partition::guest::read_through;
use hv_partition::partition::vp::spec::regs_of;
use hv_partition::ports::spec::readable_at;
use hv_partition::ports::vps::TSC;
use hv_spec::abi::decode::le_u64;
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::xsave::{self, le_value};
use hv_spec::abi::{cpu_support, reg, reg_value};
use hv_spec::hypercall::translate;
use hv_spec::state::Vp;

use super::super::regs::spec::{area, holds};
use super::super::xsave::proofs::{lemma_area_end_grows, lemma_le_bytes_value};
use super::super::xsave::spec::pkru_of;
use super::*;

verus! {

/// A page at or above 2^52 isn't present, whatever the walk would read.
pub(super) proof fn lemma_beyond<G: ChildMemory>(
    features: linear::Features,
    mem: &G,
    vp: VpRegs,
    gva_page: u64,
    flags: u64,
)
    requires
        gva_page >= 0x10_0000_0000_0000,
    ensures
        translate::walk(
            features,
            mem.aspace(),
            vp.linear(),
            vp.ss,
            vp.rflags,
            gva_page as nat,
            flags as nat,
            Map::empty(),
        ) == (translate_result::PAGE_NOT_PRESENT.0 as nat, 0nat),
{
}

/// The registers select PAE paging exactly when CR0.PG and CR4.PAE are set and IA32_EFER.LME is
/// clear.
pub(super) proof fn lemma_pae(vp: VpRegs)
    ensures
        vp.pae() == (vp.cr0 & CR0_PG != 0 && vp.cr4 & CR4_PAE != 0 && vp.efer & EFER_LME == 0),
{
}

/// Whether a PDPTE is present: bit 0.
pub(super) proof fn lemma_present(e: u64)
    ensures
        (e & 1 != 0) == bit(e, 0),
{
    assert((e & 1u64 != 0) == (e & (1u64 << 0u64) != 0)) by (bit_vector);
}

/// The four PDPTEs lie at distinct addresses in one 32-byte block, so in one guest frame.
pub(super) proof fn lemma_pdpte_addrs(cr3: u64, k: u64)
    requires
        k < 4,
    ensures
        translate::pdpte_addr(cr3, k) / 4096 == translate::pdpte_addr(cr3, 0) / 4096,
        forall|j: u64|
            j < 4 && j != k ==> #[trigger] translate::pdpte_addr(cr3, j) != translate::pdpte_addr(
                cr3,
                k,
            ),
{
    assert(((cr3 & 0xffff_ffe0) | (k << 3)) / 4096 == ((cr3 & 0xffff_ffe0) | (0u64 << 3)) / 4096)
        by (bit_vector)
        requires
            k < 4,
    ;
    assert forall|j: u64| j < 4 && j != k implies #[trigger] translate::pdpte_addr(cr3, j)
        != translate::pdpte_addr(cr3, k) by {
        assert(((cr3 & 0xffff_ffe0) | (j << 3)) != ((cr3 & 0xffff_ffe0) | (k << 3))) by (bit_vector)
            requires
                j < 4,
                k < 4,
                j != k,
        ;
    }
}

/// A word's address, shifted right by 12 bits, is its page.
pub(super) proof fn lemma_page(x: u64)
    ensures
        x >> 12 == x / 4096,
{
    assert(x >> 12u64 == x / 4096u64) by (bit_vector);
}

/// The registers that the first `k + 1` pairs of `s` give are those of the first `k`, with pair
/// `k`'s.
pub(super) proof fn lemma_regs_of_step(s: Seq<(u32, u128)>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        regs_of(s.subrange(0, k + 1)) == regs_of(s.subrange(0, k)).insert(
            s[k].0 as nat,
            s[k].1 as int,
        ),
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));
}

/// The paging features that `Paging::new` computes from the CPU's CPUID words `vendor` (leaf 0),
/// `widths` (8000_0008h EAX), `extended` (8000_0001h EDX), and `basic` (01h EDX) are hv-spec's
/// `translate::features`.
pub(super) proof fn lemma_features(
    vendor: [u32; 4],
    widths: u32,
    extended: u32,
    basic: u32,
    f: Features,
)
    requires
        hv_spec::abi::host_cpuid((0, 0)) == (
            vendor[0] as nat,
            vendor[1] as nat,
            vendor[2] as nat,
            vendor[3] as nat,
        ),
        hv_spec::abi::host_cpuid((0x8000_0008, 0)).0 == widths as nat,
        hv_spec::abi::host_cpuid((0x8000_0001, 0)).3 == extended as nat,
        hv_spec::abi::host_cpuid((1, 0)).3 == basic as nat,
        f.maxphyaddr == if (widths & 0xff) as u8 > 52 {
            52u8
        } else {
            (widths & 0xff) as u8
        },
        f.page_1g == (extended & 0x0400_0000 != 0),
        f.pse36 == (basic & 0x0002_0000 != 0),
        f.amd == translate::amd_vendor(vendor[1] as nat, vendor[3] as nat, vendor[2] as nat),
    ensures
        f@ == translate::features(),
{
    let (w, e, b) = (widths as u64, extended as u64, basic as u64);
    assert(((widths & 0xff) as u8) as u64 == w & 0xff) by (bit_vector)
        requires
            w == widths as u64,
    ;
    assert((extended & 0x0400_0000 != 0) == (e & (1u64 << 26) != 0)) by (bit_vector)
        requires
            e == extended as u64,
    ;
    assert((basic & 0x0002_0000 != 0) == (b & (1u64 << 17) != 0)) by (bit_vector)
        requires
            b == basic as u64,
    ;
}

/// The registers that `VpRegs::of` takes from the record of VP `vp`, which holds the VP's
/// registers, with the dirty fields `dirty` in place, are those that hv-spec's walk takes from the
/// VP's registers with those fields in place.
pub(super) proof fn lemma_vp_regs<B: ControlBlock>(
    vp: Vp,
    rec: Record<B>,
    features: u64,
    pkru: u32,
    dirty: Seq<(u32, u128)>,
)
    requires
        holds(rec, features, vp.regs),
        pkru as u64 == translate::pkru(vp),
    ensures
        ({
            let r = vp.regs.union_prefer_right(regs_of(dirty));
            let v = spec::vp_regs(rec, pkru, dirty);
            &&& v.linear() == translate::linear_regs(r, translate::pkru(vp))
            &&& v.ss == translate::ss_attributes(r)
            &&& v.rflags == reg_value(r, reg(name::RFLAGS)) as u64
        }),
{
    let r = vp.regs.union_prefer_right(regs_of(dirty));
    assert forall|n: nat|
        known_register(n) && n != TSC && !(rec.apic && n
            == name::TSC_DEADLINE.0) implies #[trigger] reg_value(r, n) == spec::field(
        rec,
        dirty,
        n,
    ) by {}
    assert(known_register(name::CR0.0 as nat) && known_register(name::CR3.0 as nat));
    assert(known_register(name::CR4.0 as nat) && known_register(name::EFER.0 as nat));
    assert(known_register(name::SS.0 as nat) && known_register(name::RFLAGS.0 as nat));
}

/// The PKRU that the record of VP `vp` holds is hv-spec's: its bytes, past the XSAVE header, and
/// XSTATE_BV's byte with PKRU's bit, are bytes of the area's rest, which the record holds as the
/// VP's registers have them.
pub(super) proof fn lemma_pkru<B: ControlBlock>(vp: Vp, features: u64, rec: Record<B>)
    requires
        features == xsave::features(vp.cpuid),
        xsave::area_size(features) <= 4096,
        area(rec).len() == 4096,
        holds(rec, features, vp.regs),
    ensures
        pkru_of(features, area(rec)) as u64 == translate::pkru(vp),
{
    let src = area(rec);
    let e = features;
    let sse = le_u64(src, 512) & 2 != 0;
    let q = Seq::new(
        xsave::area_size(e),
        |k: int|
            if xsave::xmm_byte(k) || xsave::xcomp_byte(k) {
                0
            } else if k == 512 {
                src[k] & 0xfd
            } else if xsave::mxcsr_byte(k) && !sse {
                xsave::mxcsr_init(k)
            } else {
                src[k]
            },
    );
    assert(xsave::rest(e, src) == le_value(q));
    lemma_le_bytes_value(q);
    lemma_area_end_grows(e, 2, 576);
    let model = xsave::area(e, vp.regs);
    assert forall|k: int|
        k == 513 || (xsave::HEADER_END <= k < xsave::area_size(e)) implies #[trigger] model[k]
        == src[k] by {
        assert(q[k] == src[k]);
    }
    reveal(cpu_support);
    assert(0x2e7u64 & (1u64 << 9u64) != 0) by (bit_vector);
}

/// The offset of `la` in a page of `t`'s size, whose shift is `shift`.
pub(super) proof fn lemma_offset(t: paging::Translation, la: u64, shift: u64)
    requires
        shift == t.size.shift(),
        12 <= shift <= 30,
    ensures
        (t.page | (la & (((1u64 << shift) - 1) as u64))) == paging::phys_addr(t, la),
{
    let hi = (shift - 1) as u64;
    assert(mask(hi, 0) == ((1u64 << shift) - 1) as u64) by {
        assert((u64::MAX >> ((63 - hi) as u64)) & (u64::MAX << 0u64) == ((1u64 << shift)
            - 1) as u64) by (bit_vector)
            requires
                hi == shift - 1,
                12 <= shift <= 30,
        ;
    }
}

/// The memory that hv-spec's walk reads through the child's address space and the words that
/// `memo` read is the memo's own.
pub(super) proof fn lemma_memory<G: ChildMemory>(mem: &G, memo: Memo)
    requires
        memo.agrees(mem),
    ensures
        translate::mem(mem.aspace(), memo.words()) == memo.mem(),
{
    hv_guest::memo::proofs::lemma_words(memo);
    assert forall|gpa: u64| #[trigger]
        translate::mem(mem.aspace(), memo.words())(gpa) == memo.mem()(gpa) by {
        mem.lemma_readable(gpa);
        if memo.read_spec(gpa) is Some {
            assert(memo.entry(gpa) is Some);
        }
    }
    assert(translate::mem(mem.aspace(), memo.words()) =~= memo.mem());
}

/// A PDPTE that can't be read fails the walk with its frame's code, which the four PDPTEs share.
pub(super) proof fn lemma_pdpt_unreadable<G: ChildMemory>(
    features: linear::Features,
    mem: &G,
    vp: VpRegs,
    gva_page: u64,
    flags: u64,
    gpa: u64,
    memo: Memo,
)
    requires
        gva_page < 0x10_0000_0000_0000,
        vp.pae(),
        exists|k: u64| k < 4 && gpa == #[trigger] translate::pdpte_addr(vp.cr3, k),
        !mem.readable(gpa),
    ensures
        translate::walk(
            features,
            mem.aspace(),
            vp.linear(),
            vp.ss,
            vp.rflags,
            gva_page as nat,
            flags as nat,
            memo.words(),
        ) == (translate::unreadable(mem.aspace(), gpa as nat), 0nat),
        translate::read_all(features, mem.aspace(), vp.linear(), gva_page as nat, memo.words()),
{
    let k = choose|k: u64| k < 4 && gpa == #[trigger] translate::pdpte_addr(vp.cr3, k);
    lemma_pdpte_addrs(vp.cr3, k);
    mem.lemma_readable(gpa);
    assert forall|j: u64| j < 4 implies !translate::readable(
        mem.aspace(),
        #[trigger] translate::pdpte_addr(vp.cr3, j) as nat,
    ) by {
        lemma_pdpte_addrs(vp.cr3, j);
    }
}

/// The PDPTEs that the walk loaded through `memo` are those that hv-spec's walk reads through the
/// memo's memory, and in PAE mode the child can read them.
pub(super) proof fn lemma_loaded<G: ChildMemory>(mem: &G, vp: VpRegs, memo: Memo, pdptes: [u64; 4])
    requires
        memo.agrees(mem),
        vp.pae() ==> forall|k: u64|
            k < 4 ==> #[trigger] memo.read_spec(translate::pdpte_addr(vp.cr3, k)) == Some(
                pdptes@[k as int],
            ),
        !vp.pae() ==> forall|k: int| 0 <= k < 4 ==> pdptes@[k] == 0,
    ensures
        translate::pdptes(memo.mem(), vp.linear()) == pdptes@,
        vp.pae() ==> translate::readable(mem.aspace(), translate::pdpte_addr(vp.cr3, 0) as nat),
{
    if vp.pae() {
        assert(memo.read_spec(translate::pdpte_addr(vp.cr3, 0)) == Some(pdptes@[0]));
        mem.lemma_readable(translate::pdpte_addr(vp.cr3, 0));
        assert forall|k: int| 0 <= k < 4 implies translate::pdptes(memo.mem(), vp.linear())[k]
            == #[trigger] pdptes@[k] by {
            assert(memo.read_spec(translate::pdpte_addr(vp.cr3, k as u64)) == Some(pdptes@[k]));
        }
    }
    assert(translate::pdptes(memo.mem(), vp.linear()) =~= pdptes@);
}

/// PDPTEs that MOV to CR3 refuses fail the walk with invalid page-table flags.
pub(super) proof fn lemma_refused<G: ChildMemory>(
    features: linear::Features,
    mem: &G,
    vp: VpRegs,
    gva_page: u64,
    flags: u64,
    memo: Memo,
    pdptes: [u64; 4],
)
    requires
        gva_page < 0x10_0000_0000_0000,
        vp.pae(),
        memo.agrees(mem),
        forall|k: u64|
            k < 4 ==> #[trigger] memo.read_spec(translate::pdpte_addr(vp.cr3, k)) == Some(
                pdptes@[k as int],
            ),
        translate::pdptes(memo.mem(), vp.linear()) == pdptes@,
        translate::readable(mem.aspace(), translate::pdpte_addr(vp.cr3, 0) as nat),
        translate::pdptes_refused(
            PaeMode { nxe: bit(vp.efer, 11), maxphyaddr: features.maxphyaddr },
            pdptes@,
        ),
    ensures
        translate::walk(
            features,
            mem.aspace(),
            vp.linear(),
            vp.ss,
            vp.rflags,
            gva_page as nat,
            flags as nat,
            memo.words(),
        ) == (translate_result::INVALID_PAGE_TABLE_FLAGS.0 as nat, 0nat),
        translate::read_all(features, mem.aspace(), vp.linear(), gva_page as nat, memo.words()),
{
    lemma_memory(mem, memo);
    hv_guest::memo::proofs::lemma_words(memo);
    assert forall|k: u64| k < 4 implies memo.words().contains_key(
        #[trigger] translate::pdpte_addr(vp.cr3, k) as nat,
    ) by {
        assert(memo.read_spec(translate::pdpte_addr(vp.cr3, k)) is Some);
    }
}

/// After the walk through `memo`, which extends `loaded`, the memo after the PDPTEs, with the
/// registers `lr` (the VP's, with the loaded PDPTEs): hv-spec's walk through the words that the
/// memo read gives the code of a word that the walk couldn't read, or otherwise the outcome of the
/// translation through the memo's memory.
pub(super) proof fn lemma_walked<G: ChildMemory>(
    features: linear::Features,
    mem: &G,
    vp: VpRegs,
    gva_page: u64,
    flags: u64,
    loaded: Memo,
    memo: Memo,
    pdptes: [u64; 4],
    lr: LinearRegs,
    r: Result<Mapping, Fault>,
)
    requires
        gva_page < 0x10_0000_0000_0000,
        memo.agrees(mem),
        memo.extends(&loaded),
        lr == (LinearRegs { pdptes: pdptes@, ..vp.linear() }),
        vp.pae() ==> forall|k: u64|
            k < 4 ==> #[trigger] loaded.read_spec(translate::pdpte_addr(vp.cr3, k)) == Some(
                pdptes@[k as int],
            ),
        translate::pdptes(loaded.mem(), vp.linear()) == pdptes@,
        vp.pae() ==> translate::readable(mem.aspace(), translate::pdpte_addr(vp.cr3, 0) as nat),
        vp.pae() ==> !translate::pdptes_refused(
            PaeMode { nxe: bit(vp.efer, 11), maxphyaddr: features.maxphyaddr },
            pdptes@,
        ),
        r matches Err(Fault::Unreadable(gpa)) ==> {
            &&& linear_reads(memo.mem(), features, lr, (gva_page * 4096) as u64, gpa)
            &&& !mem.readable(gpa)
        },
        !(r matches Err(Fault::Unreadable(_))) ==> forall|a: u64| #[trigger]
            linear_reads(memo.mem(), features, lr, (gva_page * 4096) as u64, a) ==> memo.readable(
                a,
            ),
    ensures
        translate::walk(
            features,
            mem.aspace(),
            vp.linear(),
            vp.ss,
            vp.rflags,
            gva_page as nat,
            flags as nat,
            memo.words(),
        ) == match r {
            Err(Fault::Unreadable(gpa)) => (translate::unreadable(mem.aspace(), gpa as nat), 0nat),
            _ => translate::outcome(
                features,
                memo.mem(),
                lr,
                (gva_page * 4096) as u64,
                flags as nat,
                vp.ss,
                vp.rflags,
            ),
        },
        translate::read_all(features, mem.aspace(), vp.linear(), gva_page as nat, memo.words()),
{
    let aspace = mem.aspace();
    let la = (gva_page * 4096) as u64;
    let m = translate::mem(aspace, memo.words());
    lemma_memory(mem, memo);
    if vp.pae() {
        assert forall|k: int| 0 <= k < 4 implies translate::pdptes(memo.mem(), vp.linear())[k]
            == #[trigger] pdptes@[k] by {
            let a = translate::pdpte_addr(vp.cr3, k as u64);
            assert(loaded.read_spec(a) == Some(pdptes@[k]));
            assert(loaded.entry(a) is Some);
        }
    }
    assert(translate::pdptes(memo.mem(), vp.linear()) =~= pdptes@);
    hv_guest::memo::proofs::lemma_words(memo);
    if vp.pae() {
        assert forall|k: u64| k < 4 implies memo.words().contains_key(
            #[trigger] translate::pdpte_addr(vp.cr3, k) as nat,
        ) by {
            let a = translate::pdpte_addr(vp.cr3, k);
            assert(loaded.read_spec(a) == Some(pdptes@[k as int]));
            assert(loaded.entry(a) is Some);
            assert(memo.read_spec(a) is Some);
        }
    }
    assert(LinearRegs { pdptes: translate::pdptes(m, vp.linear()), ..vp.linear() } == lr);
    match r {
        Err(Fault::Unreadable(gpa)) => {
            mem.lemma_readable(gpa);
            assert(translate::faults(features, aspace, m, lr, la));
            let c = translate::fault(features, aspace, m, lr, la);
            hv_hwspec::linear::proofs::lemma_reads_zero(m, features, lr, la, gpa, c);
            assert forall|a: u64| #[trigger]
                linear_reads(m, features, lr, la, a) && translate::readable(
                    aspace,
                    a as nat,
                ) implies memo.words().contains_key(a as nat) by {
                if !memo.words().contains_key(a as nat) {
                    hv_hwspec::linear::proofs::lemma_reads_zero(m, features, lr, la, gpa, a);
                }
            }
        },
        _ => {
            if translate::faults(features, aspace, m, lr, la) {
                let a = translate::fault(features, aspace, m, lr, la);
                mem.lemma_readable(a);
                assert(memo.entry(a) is Some);
            }
            assert forall|a: u64| #[trigger]
                linear_reads(m, features, lr, la, a) implies memo.words().contains_key(
                a as nat,
            ) by {
                assert(memo.readable(a));
                assert(memo.read_spec(a) is Some);
            }
        },
    }
}

/// The words that a walk read through a child's address space are values that loads gave at the
/// host addresses that the space maps them to, for any `gave` that holds of each load from the
/// memory's host RAM.
pub(crate) proof fn lemma_read_through<A: AddressSpace, R: HostRam>(
    mem: &SpaceMemory<A, R>,
    gave: spec_fn(u64, u64) -> bool,
)
    requires
        forall|a: u64, v: u64| mem.ram().gave(a, v) ==> #[trigger] gave(a, v),
    ensures
        forall|memory: Map<nat, nat>| #[trigger]
            read_by(mem, memory) ==> read_through(mem.space().view(), memory, gave),
{
    assert forall|memory: Map<nat, nat>| #[trigger] read_by(mem, memory) implies read_through(
        mem.space().view(),
        memory,
        gave,
    ) by {
        assert forall|gpa: u64| #[trigger] memory.contains_key(gpa as nat) implies {
            &&& memory[gpa as nat] < 0x1_0000_0000_0000_0000
            &&& exists|addr: u64|
                readable_at(mem.space().view(), gpa, addr) && #[trigger] gave(
                    addr,
                    memory[gpa as nat] as u64,
                )
        } by {
            let v = memory[gpa as nat] as u64;
            assert(mem.word(gpa, v));
            let addr = choose|addr: u64|
                readable_at(mem.space().view(), gpa, addr) && #[trigger] mem.ram().gave(addr, v);
            assert(gave(addr, v));
        }
    }
}

/// `translate_gva`'s result for VP `vp`, whose record `rec` holds its registers and XSAVE state of
/// components `features`, with the register page's dirty fields `dirty` in place and the record's
/// PKRU, `pkru`, is hv-spec's `translate::vp_gva` through the words that the walk read through
/// `mem`.
pub(crate) proof fn lemma_translated<B: ControlBlock, G: ChildMemory>(
    mem: &G,
    vp: Vp,
    rec: Record<B>,
    features: u64,
    pkru: u32,
    dirty: Seq<(u32, u128)>,
    gva_page: u64,
    flags: u64,
    r: (u32, u64),
)
    requires
        holds(rec, features, vp.regs),
        features == xsave::features(vp.cpuid),
        xsave::area_size(features) <= 4096,
        area(rec).len() == 4096,
        pkru == pkru_of(features, area(rec)),
        exists|memory: Map<nat, nat>| #[trigger]
            translate::walk(
                translate::features(),
                mem.aspace(),
                spec::vp_regs(rec, pkru, dirty).linear(),
                spec::vp_regs(rec, pkru, dirty).ss,
                spec::vp_regs(rec, pkru, dirty).rflags,
                gva_page as nat,
                flags as nat,
                memory,
            ) == (r.0 as nat, r.1 as nat) && read_by(mem, memory) && translate::read_all(
                translate::features(),
                mem.aspace(),
                spec::vp_regs(rec, pkru, dirty).linear(),
                gva_page as nat,
                memory,
            ),
    ensures
        exists|memory: Map<nat, nat>| #[trigger]
            translate::vp_gva(
                mem.aspace(),
                vp,
                gva_page as nat,
                flags as nat,
                regs_of(dirty),
                memory,
            ) == (r.0 as nat, r.1 as nat) && read_by(mem, memory) && translate::vp_read_all(
                mem.aspace(),
                vp,
                gva_page as nat,
                regs_of(dirty),
                memory,
            ),
{
    lemma_pkru(vp, features, rec);
    lemma_vp_regs(vp, rec, features, pkru, dirty);
    let memory = choose|memory: Map<nat, nat>| #[trigger]
        translate::walk(
            translate::features(),
            mem.aspace(),
            spec::vp_regs(rec, pkru, dirty).linear(),
            spec::vp_regs(rec, pkru, dirty).ss,
            spec::vp_regs(rec, pkru, dirty).rflags,
            gva_page as nat,
            flags as nat,
            memory,
        ) == (r.0 as nat, r.1 as nat) && read_by(mem, memory) && translate::read_all(
            translate::features(),
            mem.aspace(),
            spec::vp_regs(rec, pkru, dirty).linear(),
            gva_page as nat,
            memory,
        );
    assert(translate::vp_gva(
        mem.aspace(),
        vp,
        gva_page as nat,
        flags as nat,
        regs_of(dirty),
        memory,
    ) == (r.0 as nat, r.1 as nat));
}

} // verus!
