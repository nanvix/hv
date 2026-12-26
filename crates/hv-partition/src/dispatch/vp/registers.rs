// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The register calls as hv's dispatcher hands them over: their register names from the input
//! page, which must be the VP's (v0's, the hypercall page's while hv keeps it, for a stage B VP,
//! IA32_APIC_BASE, `InitialApicId`, the PIC origin, and the latched INIT and SIPI, and for a stage
//! A one, the held events'), the copy of the VP's register page that the table makes under the VP's
//! hold, which the decoding reads as `Inputs::registers`, and the values, 16 bytes each, in the
//! output page.

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::hypercall::{Status, status as code};
use hv_abi_verus::register::{RegisterName, register_name as name};
#[cfg(verus_only)]
use hv_abi_verus::vp::call_code::{GET_VP_REGISTERS, SET_VP_REGISTERS};
use hv_abi_verus::vp::{GET_REGISTERS_MAX, SET_REGISTERS_MAX};
#[cfg(verus_only)]
use hv_hypercall::call::spec::{simple_ran, simple_wrote};
#[cfg(verus_only)]
use hv_hypercall::handler::Model;
use hv_hypercall::page::{Page, read_u32, read_u64, write_u64};
#[cfg(verus_only)]
use hv_spec::abi::code as call_code;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::{
    assoc_reserved_zero, assocs, dirty_wf, known_register, vp_register,
};
#[cfg(verus_only)]
use hv_spec::abi::decode::{self, Inputs, le_u32, value};
#[cfg(verus_only)]
use hv_spec::abi::encode::{le_bytes, register_values};
#[cfg(verus_only)]
use hv_spec::abi::{U64_RANGE, reset_value};
#[cfg(verus_only)]
use hv_spec::env::proofs::lemma_runs_settle_refl;
#[cfg(verus_only)]
use hv_spec::exit::keeps_page;
#[cfg(verus_only)]
use hv_spec::exit::time::keeps_tsc_page;
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::tsc_offset_property;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{tsc_register, values_valid};
#[cfg(verus_only)]
use hv_spec::invariant::inv;
#[cfg(verus_only)]
use hv_spec::prim::Regs;
use hv_spec::state::State;
#[cfg(verus_only)]
use hv_spec::state::Vp;
#[cfg(verus_only)]
use hv_spec::system::lock::{runs_lag, runs_settle};
use vstd::prelude::*;

#[cfg(verus_only)]
use super::super::spec::assoc_at;
use super::super::status;
#[cfg(verus_keep_ghost)]
use super::proofs as vp_proofs;
use crate::partition::Partitions;
#[cfg(verus_only)]
use crate::partition::TSC_OFFSET;
#[cfg(verus_only)]
use crate::partition::vp::page::dirty_name;
use crate::partition::vp::page::read_u128;
#[cfg(verus_only)]
use crate::partition::vp::spec::{apic_lists, named, page_named, regs_of, valid_all};
#[cfg(verus_only)]
use crate::partition::{Error, Reason};
#[cfg(verus_only)]
use crate::ports::spec::{stage_b_name, stage_name};
#[cfg(verus_only)]
use crate::ports::vps::TSC;
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown, Vps};

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

/// What a register call returns: its status, the length of its output, the lock holder's view
/// after it, its output, the state that it ran in, the state after it, and the register page that
/// the decoding reads.
pub type Ran = (
    Status,
    usize,
    Ghost<State>,
    Ghost<Output>,
    Ghost<State>,
    Ghost<State>,
    Ghost<Seq<u8>>,
);

/// `n` is a register name in `first..=first + extra` (hv-spec's `decode::vp::in_names`).
fn in_names(n: u32, first: RegisterName, extra: u32) -> (r: bool)
    requires
        first.0 + extra <= u32::MAX,
    ensures
        r == decode::vp::in_names(n as nat, first, extra as nat),
{
    first.0 <= n && n <= first.0 + extra
}

/// `n` is one of v0's register names (hv-spec's `decode::vp::known_register`).
fn known(n: u32) -> (r: bool)
    ensures
        r == known_register(n as nat),
{
    n == name::INTERNAL_ACTIVITY_STATE.0 || n == name::PENDING_DEBUG_EXCEPTION.0 || in_names(
        n,
        name::PENDING_INTERRUPTION,
        3,
    ) || in_names(n, name::RAX, 0x11) || in_names(n, name::XMM0, 15) || in_names(n, name::CR0, 5)
        || in_names(n, name::DR0, 5) || in_names(n, name::ES, 7) || in_names(n, name::IDTR, 1)
        || in_names(n, name::TSC, 2) || in_names(n, name::PAT, 7) || n == name::MTRR_DEF_TYPE.0
        || in_names(n, name::MTRR_PHYS_BASE0, 7) || in_names(n, name::MTRR_PHYS_MASK0, 7)
        || in_names(n, name::MTRR_FIX64K_00000, 10) || n == name::TSC_AUX.0 || n == name::XSS.0
        || in_names(n, name::S_CET, 1) || n == name::INTERRUPT_SSP_TABLE_ADDR.0 || n
        == name::TSC_DEADLINE.0
}

/// `n` is the name of one of the synthetic MSRs' registers whose page hv keeps, as `kept` says of
/// the hypercall page and the reference TSC page (`page_named`).
fn page_register(n: u32, kept: (bool, bool)) -> (r: bool)
    ensures
        r == page_named(kept, n as nat),
{
    if n == name::REFERENCE_TSC.0 {
        kept.1
    } else {
        kept.0 && (n == name::HYPERCALL.0 || n == name::GUEST_OS_ID.0)
    }
}

/// `n` is a name that only the VPs of one stage have (`ports::spec::stage_name`): in stage B, if
/// `apic`, IA32_APIC_BASE, `InitialApicId`, the PIC origin, or the latched INIT and SIPI, and in
/// stage A, one of the held events'.
fn stage_register(n: u32, apic: bool) -> (r: bool)
    ensures
        r == stage_name(apic, n as nat),
{
    if apic {
        n == name::APIC_BASE.0 || n == name::INITIAL_APIC_ID.0 || n
            == name::PENDING_INTERRUPTION_ORIGIN.0 || n == name::LATCHED_INIT_SIPI.0
    } else {
        n == name::HELD_EVENTS0.0 || n == name::HELD_EVENTS1.0
    }
}

/// Writes `v`, little-endian, to `page[off..off + 16]`.
fn write_u128(page: &mut Page, off: usize, v: u128)
    requires
        off + 16 <= PAGE_SIZE,
    ensures
        final(page)@ == old(page)@.take(off as int) + le_bytes(v as nat, 16) + old(page)@.skip(
            off + 16,
        ),
{
    let ghost before = page@;
    write_u64(page, off, v as u64);
    write_u64(page, off + 8, (v >> 64u32) as u64);
    proof {
        vp_proofs::lemma_le_bytes_u128(v);
        assert(page@ =~= before.take(off as int) + le_bytes(v as nat, 16) + before.skip(off + 16));
    }
}

/// SET_VP_REGISTERS' entries from input page `input`, into `pairs`: as many `RegisterAssoc`s after
/// the header as the count at 12 says, up to `SET_REGISTERS_MAX`, each with zero reserved fields
/// and a name of the VP's: v0's; one that only the VPs of its stage have, stage B if `apic`
/// (`stage_register`); or one of the child's synthetic MSRs' while hv keeps their page (`kept`). It
/// returns the count, or the status with which hv-spec's decoding in `_pre` refuses the input.
fn set_registers_pairs(
    input: &Page,
    pairs: &mut [(u32, u128); SET_REGISTERS_MAX as usize],
    kept: (bool, bool),
    apic: bool,
    _pre: Ghost<State>,
) -> (r: Result<u32, Status>)
    requires
        inv(_pre@),
        ({
            let v = decode::header_vp(input@);
            kept == (
                _pre@.is_child(v.partition) && keeps_page(_pre@.partitions[v.partition]),
                _pre@.is_child(v.partition) && keeps_tsc_page(_pre@.partitions[v.partition]),
            )
        }),
        apic == (_pre@.is_child(decode::header_vp(input@).partition)
            && _pre@.partitions[decode::header_vp(input@).partition].apic),
    ensures
        match r {
            Ok(count) => {
                &&& count == le_u32(input@, 12)
                &&& count <= SET_REGISTERS_MAX
                &&& final(pairs)@.len() == SET_REGISTERS_MAX
                &&& forall|j: int|
                    0 <= j < count ==> #[trigger] assoc_reserved_zero(input@, 16 + 32 * j)
                &&& forall|j: int|
                    0 <= j < count ==> #[trigger] final(pairs)@[j] == assoc_at(input@, j)
                &&& forall|j: int|
                    0 <= j < count ==> vp_register(
                        _pre@,
                        decode::header_vp(input@),
                        #[trigger] le_u32(input@, 16 + 32 * j) as nat,
                    )
            },
            Err(status) => forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(SET_VP_REGISTERS) ==> simple_ran(
                    _pre@,
                    _pre@,
                    #[trigger] decode::vp::decode(_pre@, i),
                    status,
                    Output::None,
                ),
        },
{
    hide(decode::vp::decode);
    let count = read_u32(input, 12);
    if count > SET_REGISTERS_MAX {
        proof {
            assert forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(
                    SET_VP_REGISTERS,
                ) implies #[trigger] decode::vp::decode(_pre@, i) == decode::invalid(i) by {
                vp_proofs::lemma_set_registers_invalid(_pre@, i, 0);
            }
        }
        return Err(code::INVALID_PARAMETER);
    }
    let mut k: usize = 0;
    while k < count as usize
        invariant
            count == le_u32(input@, 12),
            count <= SET_REGISTERS_MAX,
            k <= count,
            forall|j: int| 0 <= j < k ==> #[trigger] assoc_reserved_zero(input@, 16 + 32 * j),
        decreases count - k,
    {
        let off = 16 + 32 * k;
        if read_u32(input, off + 4) != 0 || read_u32(input, off + 8) != 0 || read_u32(
            input,
            off + 12,
        ) != 0 {
            proof {
                assert(!assoc_reserved_zero(input@, 16 + 32 * k));
                assert forall|i: Inputs|
                    i.page == input@ && call_code(i.rcx) == value(
                        SET_VP_REGISTERS,
                    ) implies #[trigger] decode::vp::decode(_pre@, i) == decode::invalid(i) by {
                    vp_proofs::lemma_set_registers_invalid(_pre@, i, k as int);
                }
            }
            return Err(code::INVALID_PARAMETER);
        }
        k += 1;
    }
    let mut k: usize = 0;
    proof {
        vp_proofs::lemma_vp_registers_named(_pre@, decode::header_vp(input@), kept, apic);
    }
    while k < count as usize
        invariant
            count == le_u32(input@, 12),
            count <= SET_REGISTERS_MAX,
            k <= count,
            pairs@.len() == SET_REGISTERS_MAX,
            forall|j: int| 0 <= j < count ==> #[trigger] assoc_reserved_zero(input@, 16 + 32 * j),
            forall|j: int| 0 <= j < k ==> #[trigger] pairs@[j] == assoc_at(input@, j),
            forall|j: int|
                0 <= j < k ==> vp_register(
                    _pre@,
                    decode::header_vp(input@),
                    #[trigger] le_u32(input@, 16 + 32 * j) as nat,
                ),
            forall|n: nat| #[trigger]
                vp_register(_pre@, decode::header_vp(input@), n) == (known_register(n)
                    || stage_name(apic, n) || page_named(kept, n)),
        decreases count - k,
    {
        let off = 16 + 32 * k;
        let n = read_u32(input, off);
        if !known(n) && !stage_register(n, apic) && !page_register(n, kept) {
            proof {
                assert(!vp_register(
                    _pre@,
                    decode::header_vp(input@),
                    le_u32(input@, 16 + 32 * k) as nat,
                ));
                assert forall|i: Inputs|
                    i.page == input@ && call_code(i.rcx) == value(
                        SET_VP_REGISTERS,
                    ) implies #[trigger] decode::vp::decode(_pre@, i) == decode::malformed(
                    i.rcx,
                    code::UNKNOWN_REGISTER_NAME,
                ) by {
                    vp_proofs::lemma_set_registers_unknown(_pre@, i, k as int);
                }
            }
            return Err(code::UNKNOWN_REGISTER_NAME);
        }
        pairs[k] = (n, read_u128(input, off + 16));
        k += 1;
    }
    Ok(count)
}

/// GET_VP_REGISTERS' output: the values `values` of the `count` registers that input page `input`
/// names, 16 bytes each, in order, as `regs` holds them, the TSC's a 64-bit count
/// (`register_values`). It's a function of its own, which keeps `get_vp_registers_call` within the
/// rlimit.
fn write_values(
    output: &mut Page,
    values: &[u128; GET_REGISTERS_MAX as usize],
    count: u32,
    Ghost(input): Ghost<Seq<u8>>,
    Ghost(regs): Ghost<hv_spec::prim::Regs>,
)
    requires
        count <= GET_REGISTERS_MAX,
        old(output)@.len() == PAGE_SIZE,
        forall|j: int|
            0 <= j < count ==> #[trigger] values@[j] as int == hv_spec::abi::reg_value(
                regs,
                le_u32(input, 16 + 4 * j) as nat,
            ),
        forall|j: int|
            0 <= j < count && le_u32(input, 16 + 4 * j) as nat == tsc_register()
                ==> #[trigger] values@[j] < U64_RANGE,
    ensures
        final(output)@.len() == PAGE_SIZE,
        final(output)@.take(16 * count) == register_values(input, regs, count as nat),
{
    let mut k: usize = 0;
    proof {
        assert(output@.take(0) =~= register_values(input, regs, 0));
    }
    while k < count as usize
        invariant
            k <= count <= GET_REGISTERS_MAX,
            values@.len() == GET_REGISTERS_MAX,
            output@.len() == PAGE_SIZE,
            forall|j: int|
                0 <= j < count ==> #[trigger] values@[j] as int == hv_spec::abi::reg_value(
                    regs,
                    le_u32(input, 16 + 4 * j) as nat,
                ),
            forall|j: int|
                0 <= j < count && le_u32(input, 16 + 4 * j) as nat == tsc_register()
                    ==> #[trigger] values@[j] < U64_RANGE,
            output@.take(16 * k) == register_values(input, regs, k as nat),
        decreases count - k,
    {
        let ghost before = output@;
        write_u128(output, 16 * k, values[k]);
        proof {
            vp_proofs::lemma_register_values_step(
                input,
                regs,
                k as int,
                before,
                output@,
                values@[k as int],
            );
        }
        k += 1;
    }
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// GET_VP_REGISTERS from input page `input`, from CPU `me`, into `output`: the VP that the
    /// header names, and as many register names after the header as the count at 12 says, up to
    /// `GET_REGISTERS_MAX`, each v0's, for a stage B child one that only a stage B VP has
    /// (IA32_APIC_BASE, `InitialApicId`, the PIC origin, or the latched INIT and SIPI), for a stage
    /// A one, one of the held events', or, while hv keeps the child's hypercall page, one of the
    /// page's. The output holds their values, 16 bytes each, in order.
    /// It returns its status, the output's length, the lock holder's view after it, its output, the
    /// state that it ran in, the state after it, as DELETE_VP's, and the register page that the
    /// decoding reads: the table's copy, or a zeroed page if the call made none.
    #[verifier::spinoff_prover]
    pub fn get_vp_registers_call(
        &mut self,
        pre: Ghost<State>,
        me: u32,
        input: &Page,
        output: &mut Page,
    ) -> (r: Ran)
        requires
            old(self).refines(pre@),
            inv(pre@),
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            r.1 <= PAGE_SIZE,
            runs_settle(pre@, r.4@, me as nat),
            r.5@ == r.2@ || runs_lag(r.2@, r.5@, me as nat),
            forall|i: Inputs|
                i.page == input@ && i.registers == r.6@ && call_code(i.rcx) == value(
                    GET_VP_REGISTERS,
                ) ==> {
                    &&& simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@)
                    &&& simple_wrote(
                        r.4@,
                        i,
                        decode::vp::decode(r.4@, i),
                        r.0,
                        r.3@,
                        final(output)@,
                        r.1 as nat,
                    )
                },
    {
        let mut page = [0u8;4096];
        proof {
            lemma_runs_settle_refl(pre@, me as nat);
            vp_proofs::lemma_zero_page(page@);
        }
        let count = read_u32(input, 12);
        if count > GET_REGISTERS_MAX {
            proof {
                assert forall|i: Inputs|
                    i.page == input@ && call_code(i.rcx) == value(
                        GET_VP_REGISTERS,
                    ) implies #[trigger] decode::vp::decode(pre@, i) == decode::invalid(i) by {
                    vp_proofs::lemma_get_registers_count(pre@, i);
                }
                proofs::lemma_get_registers_refused(
                    pre@,
                    input@,
                    page@,
                    output@,
                    code::INVALID_PARAMETER,
                );
            }
            return (code::INVALID_PARAMETER, 0, pre, Ghost(Output::None), pre, pre, Ghost(page@));
        }
        let kept = self.page_kept(read_u64(input, 0), pre);
        let apic = self.apic_partition(read_u64(input, 0), pre);
        proof {
            vp_proofs::lemma_vp_registers_named(pre@, decode::header_vp(input@), kept, apic);
        }
        let mut names = [0u32;GET_REGISTERS_MAX as usize];
        let mut k: usize = 0;
        while k < count as usize
            invariant
                self.refines(pre@),
                runs_settle(pre@, pre@, me as nat),
                count == le_u32(input@, 12),
                count <= GET_REGISTERS_MAX,
                k <= count,
                names@.len() == GET_REGISTERS_MAX,
                forall|j: int| 0 <= j < k ==> #[trigger] names@[j] == le_u32(input@, 16 + 4 * j),
                forall|j: int|
                    0 <= j < k ==> vp_register(
                        pre@,
                        decode::header_vp(input@),
                        #[trigger] le_u32(input@, 16 + 4 * j) as nat,
                    ),
                forall|n: nat| #[trigger]
                    vp_register(pre@, decode::header_vp(input@), n) == (known_register(n)
                        || stage_name(apic, n) || page_named(kept, n)),
            decreases count - k,
        {
            let n = read_u32(input, 16 + 4 * k);
            if !known(n) && !stage_register(n, apic) && !page_register(n, kept) {
                proof {
                    assert(!vp_register(
                        pre@,
                        decode::header_vp(input@),
                        le_u32(input@, 16 + 4 * k) as nat,
                    ));
                    assert forall|i: Inputs|
                        i.page == input@ && call_code(i.rcx) == value(
                            GET_VP_REGISTERS,
                        ) implies #[trigger] decode::vp::decode(pre@, i) == decode::malformed(
                        i.rcx,
                        code::UNKNOWN_REGISTER_NAME,
                    ) by {
                        vp_proofs::lemma_get_registers_unknown(pre@, i, k as int);
                    }
                    proofs::lemma_get_registers_refused(
                        pre@,
                        input@,
                        page@,
                        output@,
                        code::UNKNOWN_REGISTER_NAME,
                    );
                }
                return (
                    code::UNKNOWN_REGISTER_NAME,
                    0,
                    pre,
                    Ghost(Output::None),
                    pre,
                    pre,
                    Ghost(page@),
                );
            }
            names[k] = n;
            k += 1;
        }
        let all: &[u32] = &names;
        let names = &all[..count as usize];
        proof {
            assert(names@ == all@.take(count as int));
            assert forall|j: int| 0 <= j < names@.len() implies named::<V>(
                pre@,
                decode::header_vp(input@).partition,
                #[trigger] names@[j] as nat,
            ) by {
                assert(names@[j] == le_u32(input@, 16 + 4 * j));
            }
        }
        self.get_registers_named(pre, me, input, output, names, &mut page)
    }

    /// GET_VP_REGISTERS from input page `input`, from CPU `me`, into `output`, once its decoding
    /// found `names`, the page's register names, each a register of the VP that the header names:
    /// the table's read of them, and their values in the output, 16 bytes each, in order, with
    /// `page`, a page that sets no reserved dirty bit, for the table's copy of the VP's register
    /// page. It returns what `get_vp_registers_call` does. The decoding and the read are apart,
    /// each in a query of its own, as #2316 split the partition calls: together, the read's
    /// contract, the decoding's refusals, and their loop made one query that ran past the rlimit
    /// under some of Z3's seeds once #2347 grew the fast paths.
    #[verifier::spinoff_prover]
    fn get_registers_named(
        &mut self,
        pre: Ghost<State>,
        me: u32,
        input: &Page,
        output: &mut Page,
        names: &[u32],
        page: &mut Page,
    ) -> (r: Ran)
        requires
            old(self).refines(pre@),
            inv(pre@),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
            names@.len() == le_u32(input@, 12) <= GET_REGISTERS_MAX,
            dirty_wf(old(page)@),
            forall|j: int|
                0 <= j < names@.len() ==> #[trigger] names@[j] == le_u32(input@, 16 + 4 * j),
            forall|j: int|
                0 <= j < names@.len() ==> vp_register(
                    pre@,
                    decode::header_vp(input@),
                    #[trigger] le_u32(input@, 16 + 4 * j) as nat,
                ),
            forall|j: int|
                0 <= j < names@.len() ==> named::<V>(
                    pre@,
                    decode::header_vp(input@).partition,
                    #[trigger] names@[j] as nat,
                ),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            r.1 <= PAGE_SIZE,
            runs_settle(pre@, r.4@, me as nat),
            r.5@ == r.2@ || runs_lag(r.2@, r.5@, me as nat),
            forall|i: Inputs|
                i.page == input@ && i.registers == r.6@ && call_code(i.rcx) == value(
                    GET_VP_REGISTERS,
                ) ==> {
                    &&& simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@)
                    &&& simple_wrote(
                        r.4@,
                        i,
                        decode::vp::decode(r.4@, i),
                        r.0,
                        r.3@,
                        final(output)@,
                        r.1 as nat,
                    )
                },
    {
        let count = names.len() as u32;
        let mut values = [0u128;GET_REGISTERS_MAX as usize];
        proof {
            assert(names@.take(count as int) =~= names@);
            vp_proofs::lemma_names(input@, names@, count as nat);
            reveal(tsc_register);
        }
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let (r, post, lin, _out) = self.get_vp_registers(
            p,
            index,
            names,
            page,
            &mut values,
            me,
            pre,
        );
        proof {
            proofs::lemma_get_registers_decode(pre@, lin@, me as nat, input@);
        }
        match r {
            Ok(()) => {
                proof {
                    assert forall|j: int| 0 <= j < count implies #[trigger] values@[j] as int
                        == hv_spec::abi::reg_value(_out@, le_u32(input@, 16 + 4 * j) as nat) by {
                        assert(names@[j] == le_u32(input@, 16 + 4 * j));
                    }
                    assert forall|j: int|
                        0 <= j < count && le_u32(input@, 16 + 4 * j) as nat
                            == tsc_register() implies #[trigger] values@[j] < U64_RANGE by {
                        assert(names@[j] == le_u32(input@, 16 + 4 * j));
                    }
                }
                write_values(output, &values, count, Ghost(input@), Ghost(_out@));
                proof {
                    proofs::lemma_get_registers_ok(
                        pre@,
                        lin@,
                        input@,
                        names@,
                        page@,
                        _out@,
                        output@,
                    );
                }
                (
                    code::SUCCESS,
                    16 * count as usize,
                    post,
                    Ghost(Output::State { regs: _out@ }),
                    lin,
                    post,
                    Ghost(page@),
                )
            },
            Err(e) => {
                let ghost after = if e == Error::Invalid(Reason::VpState) {
                    lin@
                } else {
                    post@
                };
                proof {
                    proofs::lemma_get_registers_failed(
                        pre@,
                        lin@,
                        post@,
                        me as nat,
                        e,
                        input@,
                        page@,
                        output@,
                    );
                }
                (status(e), 0, post, Ghost(Output::None), lin, Ghost(after), Ghost(page@))
            },
        }
    }

    /// SET_VP_REGISTERS from input page `input`, from CPU `me`: the VP that the header names, and
    /// as many `RegisterAssoc`s after the header as the count at 12 says, up to
    /// `SET_REGISTERS_MAX`, each with zero reserved fields, a name of the VP's (v0's, for a stage B
    /// child IA32_APIC_BASE, `InitialApicId`, the PIC origin, and the latched INIT and SIPI, for a
    /// stage A one the held events', and the hypercall page's while hv keeps it), and a value that
    /// the VP may hold, where a later one for a name replaces an earlier one; a stage B child's go
    /// through `set_apic_registers_call`. It returns what GET_VP_REGISTERS does, with no output.
    #[verifier::spinoff_prover]
    pub fn set_vp_registers_call(&mut self, pre: Ghost<State>, me: u32, input: &Page) -> (r: Ran)
        requires
            old(self).refines(pre@),
            inv(pre@),
            forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            r.1 == 0,
            runs_settle(pre@, r.4@, me as nat),
            r.5@ == r.2@ || runs_lag(r.2@, r.5@, me as nat),
            forall|i: Inputs|
                i.page == input@ && i.registers == r.6@ && call_code(i.rcx) == value(
                    SET_VP_REGISTERS,
                ) ==> simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@),
    {
        let mut page = [0u8;4096];
        proof {
            lemma_runs_settle_refl(pre@, me as nat);
            vp_proofs::lemma_zero_page(page@);
        }
        let mut pairs = [(0u32, 0u128);SET_REGISTERS_MAX as usize];
        let kept = self.page_kept(read_u64(input, 0), pre);
        let apic = self.apic_partition(read_u64(input, 0), pre);
        let count = match set_registers_pairs(input, &mut pairs, kept, apic, pre) {
            Ok(count) => count,
            Err(status) => {
                return (status, 0, pre, Ghost(Output::None), pre, pre, Ghost(page@));
            },
        };
        let all: &[(u32, u128)] = &pairs;
        let pairs = &all[..count as usize];
        proof {
            assert(pairs@ == all@.take(count as int));
        }
        if apic {
            proof {
                proofs::lemma_apic_set_lists::<V>(pre@, input@, all@);
            }
            return self.set_apic_registers_call(pre, me, input, pairs);
        }
        proof {
            proofs::lemma_set_registers_lists::<V>(pre@, input@, all@, kept);
        }
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let (r, post, lin, out) = self.set_vp_registers(p, index, pairs, &mut page, me, pre);
        proof {
            proofs::lemma_set_registers_decode(pre@, lin@, me as nat, input@);
        }
        match r {
            Ok(()) => {
                proof {
                    proofs::lemma_set_registers_ok::<V>(
                        pre@,
                        lin@,
                        post@,
                        out@,
                        input@,
                        pairs@,
                        page@,
                    );
                }
                (code::SUCCESS, 0, post, out, lin, post, Ghost(page@))
            },
            Err(e) => {
                let ghost after = if e == Error::Invalid(Reason::VpState) || e == Error::Invalid(
                    Reason::RegisterValue,
                ) || e == Error::Invalid(Reason::Parameter) {
                    lin@
                } else {
                    post@
                };
                proof {
                    if e == Error::Invalid(Reason::RegisterValue) {
                        proofs::lemma_set_registers_refused_ran::<V>(
                            pre@,
                            lin@,
                            me as nat,
                            input@,
                            pairs@,
                            page@,
                        );
                    } else {
                        proofs::lemma_set_registers_failed(
                            pre@,
                            lin@,
                            post@,
                            me as nat,
                            e,
                            input@,
                            page@,
                        );
                    }
                }
                (status(e), 0, post, Ghost(Output::None), lin, Ghost(after), Ghost(page@))
            },
        }
    }

    /// SET_VP_REGISTERS from input page `input`, from CPU `me`, for a VP of a stage B child, with
    /// `pairs`, the input's `RegisterAssoc`s, as `set_registers_pairs` read them: what
    /// `set_vp_registers_call` does for a stage A child, through the table's `set_apic_registers`,
    /// but a pair that names `InitialApicId` fails the call with INVALID_PARTITION_STATE once the
    /// child is finalized, and the values that the APIC side holds pass hv-spec's fold
    /// (`decode::vp::folded`). It's a function of its own, which keeps `set_vp_registers_call`
    /// within the rlimit.
    #[verifier::spinoff_prover]
    fn set_apic_registers_call(
        &mut self,
        pre: Ghost<State>,
        me: u32,
        input: &Page,
        pairs: &[(u32, u128)],
    ) -> (r: Ran)
        requires
            old(self).refines(pre@),
            inv(pre@),
            forall|n: nat| #[trigger] V::reset_value(n) == reset_value(n),
            forall|vp: Vp, regs: Regs| #[trigger]
                values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
            pre@.is_child(decode::header_vp(input@).partition),
            pre@.partitions[decode::header_vp(input@).partition].apic,
            le_u32(input@, 12) <= SET_REGISTERS_MAX,
            forall|j: int|
                0 <= j < le_u32(input@, 12) ==> #[trigger] assoc_reserved_zero(input@, 16 + 32 * j),
            forall|j: int|
                0 <= j < le_u32(input@, 12) ==> vp_register(
                    pre@,
                    decode::header_vp(input@),
                    #[trigger] le_u32(input@, 16 + 32 * j) as nat,
                ),
            tsc_register() == TSC as nat,
            tsc_offset_property() == TSC_OFFSET as nat,
            apic_lists::<V>(pairs@),
            forall|n: nat| dirty_name(n) ==> #[trigger] V::known(n),
            pairs@.len() == le_u32(input@, 12),
            forall|j: int| 0 <= j < pairs@.len() ==> #[trigger] pairs@[j] == assoc_at(input@, j),
            forall|j: int| 0 <= j < pairs@.len() ==> stage_b_name(#[trigger] pairs@[j].0 as nat),
            regs_of(pairs@) == assocs(input@, pairs@.len()),
        ensures
            final(self).refines(r.2@),
            final(self).kept(old(self)),
            r.1 == 0,
            runs_settle(pre@, r.4@, me as nat),
            r.5@ == r.2@ || runs_lag(r.2@, r.5@, me as nat),
            forall|i: Inputs|
                i.page == input@ && i.registers == r.6@ && call_code(i.rcx) == value(
                    SET_VP_REGISTERS,
                ) ==> simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@),
    {
        let mut page = [0u8;4096];
        proof {
            vp_proofs::lemma_zero_page(page@);
        }
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let (r, post, lin, out) = self.set_apic_registers(p, index, pairs, &mut page, me, pre);
        proof {
            proofs::lemma_apic_set_decode(pre@, lin@, me as nat, input@);
        }
        match r {
            Ok(()) => {
                proof {
                    proofs::lemma_apic_set_ok::<V>(pre@, lin@, post@, out@, input@, pairs@, page@);
                }
                (code::SUCCESS, 0, post, out, lin, post, Ghost(page@))
            },
            Err(e) => {
                proof {
                    if e == Error::Invalid(Reason::RegisterValue) {
                        proofs::lemma_apic_set_refused::<V>(pre@, lin@, input@, pairs@, page@);
                    } else {
                        proofs::lemma_apic_set_failed(
                            pre@,
                            lin@,
                            post@,
                            me as nat,
                            e,
                            input@,
                            pairs@,
                            page@,
                        );
                    }
                }
                (status(e), 0, post, Ghost(Output::None), lin, lin, Ghost(page@))
            },
        }
    }
}

} // verus!
