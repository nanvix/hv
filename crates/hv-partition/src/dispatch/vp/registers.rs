// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The register calls as hv's dispatcher hands them over: their register names from the input
//! page, which must be the VP's (v0's, and the hypercall page's while hv keeps it), the copy of
//! the VP's register page that the table makes under the VP's hold, which the decoding reads as
//! `Inputs::registers`, and the values, 16 bytes each, in the output page.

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
use hv_spec::abi::decode::vp::{assoc_reserved_zero, dirty, known_register, vp_register};
#[cfg(verus_only)]
use hv_spec::abi::decode::{self, Inputs, le_u32, value};
#[cfg(verus_only)]
use hv_spec::abi::encode::{le_bytes, register_values};
#[cfg(verus_only)]
use hv_spec::abi::{U64_RANGE, reset_value};
#[cfg(verus_only)]
use hv_spec::env::proofs::lemma_runs_settle_refl;
#[cfg(verus_only)]
use hv_spec::env::runs_settle;
#[cfg(verus_only)]
use hv_spec::exit::keeps_page;
#[cfg(verus_only)]
use hv_spec::hypercall::Call;
use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::hypercall::partition::tsc_offset_property;
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{page_registers, tsc_register, values_valid};
#[cfg(verus_only)]
use hv_spec::invariant::inv;
#[cfg(verus_only)]
use hv_spec::prim::{Regs, VpRef};
use hv_spec::state::State;
#[cfg(verus_only)]
use hv_spec::state::{Activity, Vp};
use vstd::prelude::*;

#[cfg(verus_only)]
use super::super::spec::assoc_at;
use super::super::status;
#[cfg(verus_keep_ghost)]
use super::proofs;
use crate::partition::Partitions;
#[cfg(verus_only)]
use crate::partition::vp::page::dirty_name;
use crate::partition::vp::page::read_u128;
#[cfg(verus_only)]
use crate::partition::vp::spec::{named, regs_of, set_registers, taken, valid_all};
#[cfg(verus_only)]
use crate::partition::{Error, Reason};
#[cfg(verus_only)]
use crate::ports::vps::{INTERNAL_ACTIVITY_STATE, INTERRUPT_STATE};
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown, Vps};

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

/// `n` is one of the hypercall page's register names (hv-spec's `vp::page_registers`).
fn page_register(n: u32) -> (r: bool)
    ensures
        r == page_registers().contains(n as nat),
{
    n == name::HYPERCALL.0 || n == name::GUEST_OS_ID.0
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
        proofs::lemma_le_bytes_u128(v);
        assert(page@ =~= before.take(off as int) + le_bytes(v as nat, 16) + before.skip(off + 16));
    }
}

/// SET_VP_REGISTERS' entries from input page `input`, into `pairs`: as many `RegisterAssoc`s after
/// the header as the count at 12 says, up to `SET_REGISTERS_MAX`, each with zero reserved fields
/// and a name of the VP's, v0's or, while hv keeps the child's page (`kept`), the hypercall page's.
/// It returns the count, or the status with which hv-spec's decoding in `_pre` refuses the input.
fn set_registers_pairs(
    input: &Page,
    pairs: &mut [(u32, u128); SET_REGISTERS_MAX as usize],
    kept: bool,
    _pre: Ghost<State>,
) -> (r: Result<u32, Status>)
    requires
        inv(_pre@),
        !_pre@.platform.apic,
        kept == (_pre@.is_child(decode::header_vp(input@).partition) && keeps_page(
            _pre@.partitions[decode::header_vp(input@).partition],
        )),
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
                proofs::lemma_set_registers_invalid(_pre@, i, 0);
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
                    proofs::lemma_set_registers_invalid(_pre@, i, k as int);
                }
            }
            return Err(code::INVALID_PARAMETER);
        }
        k += 1;
    }
    let mut k: usize = 0;
    proof {
        proofs::lemma_vp_registers_kept(_pre@, decode::header_vp(input@), kept);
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
                vp_register(_pre@, decode::header_vp(input@), n) == (known_register(n) || (kept
                    && page_registers().contains(n))),
        decreases count - k,
    {
        let off = 16 + 32 * k;
        let n = read_u32(input, off);
        if !known(n) && !(kept && page_register(n)) {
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
                    proofs::lemma_set_registers_unknown(_pre@, i, k as int);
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
            proofs::lemma_register_values_step(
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
    /// `GET_REGISTERS_MAX`, each v0's or, while hv keeps the child's hypercall page, one of the
    /// page's. The output holds their values, 16 bytes each, in order. It returns its status, the
    /// output's length, the lock holder's view after it, its output, the state that it ran in, the
    /// state after it, as DELETE_VP's, and the register page that the decoding reads: the table's
    /// copy, or a zeroed page if the call made none.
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
            r.5@ == r.2@ || runs_settle(r.2@, r.5@, me as nat),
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
        hide(decode::vp::decode);
        // The callees' contracts give the invariant and the runs' settling whole.
        hide(runs_settle);
        hide(inv);
        let mut page = [0u8;4096];
        proof {
            lemma_runs_settle_refl(pre@, me as nat);
            proofs::lemma_zero_page(page@);
        }
        let count = read_u32(input, 12);
        if count > GET_REGISTERS_MAX {
            proof {
                assert forall|i: Inputs|
                    i.page == input@ && call_code(i.rcx) == value(
                        GET_VP_REGISTERS,
                    ) implies #[trigger] decode::vp::decode(pre@, i) == decode::invalid(i) by {
                    proofs::lemma_get_registers_count(pre@, i);
                }
            }
            return (code::INVALID_PARAMETER, 0, pre, Ghost(Output::None), pre, pre, Ghost(page@));
        }
        let kept = self.page_kept(read_u64(input, 0), pre);
        proof {
            self.lemma_stage_a(pre@);
            proofs::lemma_vp_registers_kept(pre@, decode::header_vp(input@), kept);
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
                    vp_register(pre@, decode::header_vp(input@), n) == (known_register(n) || (kept
                        && page_registers().contains(n))),
            decreases count - k,
        {
            let n = read_u32(input, 16 + 4 * k);
            if !known(n) && !(kept && page_register(n)) {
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
                        proofs::lemma_get_registers_unknown(pre@, i, k as int);
                    }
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
        let mut values = [0u128;GET_REGISTERS_MAX as usize];
        proof {
            assert(names@ == all@.take(count as int));
            proofs::lemma_names(input@, all@, count as nat);
            reveal(tsc_register);
        }
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        proof {
            assert forall|j: int| 0 <= j < names@.len() implies named::<V>(
                pre@,
                p as nat,
                #[trigger] names@[j] as nat,
            ) by {
                assert(names@[j] == le_u32(input@, 16 + 4 * j));
            }
        }
        let (r, post, lin, _out) = self.get_vp_registers(
            p,
            index,
            names,
            &mut page,
            &mut values,
            me,
            pre,
        );
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let ghost call = Call::GetVpState {
            vp: v,
            ids: decode::vp::names(input@, count as nat),
            dirty: if decode::vp::has_run_page(lin@, v) {
                decode::vp::dirty(page@)
            } else {
                Map::empty()
            },
        };
        proof {
            proofs::lemma_vp_registers_settle(pre@, lin@, decode::header_vp(input@), me as nat);
            assert forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(
                    GET_VP_REGISTERS,
                ) implies #[trigger] decode::vp::decode(lin@, i) == proofs::get_registers_call(
                lin@,
                i,
            ) by {
                proofs::lemma_get_registers_known(lin@, i);
            }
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
                    hv_spec::env::proofs::lemma_pool_moves_refl(lin@);
                    proofs::lemma_register_values_len(input@, _out@, count as nat);
                    assert(lin@.has_vp(v));
                    assert(output@.take(16 * count) == register_values(
                        input@,
                        _out@,
                        count as nat,
                    ));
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
                let ghost failed = e == Error::Invalid(Reason::VpState);
                let ghost malformed = e == Error::Invalid(Reason::Parameter);
                proof {
                    if failed {
                        assert(lin@.has_vp(v) && decode::vp::dirty_wf(page@));
                        proofs::lemma_ran(lin@, lin@, call, Err(e));
                    } else if malformed {
                        assert(lin@.has_vp(v));
                    } else {
                        proofs::lemma_ran(pre@, post@, call, Err(e));
                    }
                }
                let ghost after = if failed {
                    lin@
                } else {
                    post@
                };
                (status(e), 0, post, Ghost(Output::None), lin, Ghost(after), Ghost(page@))
            },
        }
    }

    /// SET_VP_REGISTERS from input page `input`, from CPU `me`: the VP that the header names, and
    /// as many `RegisterAssoc`s after the header as the count at 12 says, up to
    /// `SET_REGISTERS_MAX`, each with zero reserved fields, a name of the VP's (v0's, and the
    /// hypercall page's while hv keeps it), and a value that the VP may hold, where a later one for
    /// a name replaces an earlier one. It returns what GET_VP_REGISTERS does, with no output.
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
            r.5@ == r.2@ || runs_settle(r.2@, r.5@, me as nat),
            forall|i: Inputs|
                i.page == input@ && i.registers == r.6@ && call_code(i.rcx) == value(
                    SET_VP_REGISTERS,
                ) ==> simple_ran(r.4@, r.5@, #[trigger] decode::vp::decode(r.4@, i), r.0, r.3@),
    {
        hide(decode::vp::decode);
        // The callees' contracts give the invariant and the runs' settling whole.
        hide(runs_settle);
        hide(inv);
        let mut page = [0u8;4096];
        proof {
            lemma_runs_settle_refl(pre@, me as nat);
            proofs::lemma_zero_page(page@);
        }
        let mut pairs = [(0u32, 0u128);SET_REGISTERS_MAX as usize];
        proof {
            self.lemma_stage_a(pre@);
        }
        let kept = self.page_kept(read_u64(input, 0), pre);
        let count = match set_registers_pairs(input, &mut pairs, kept, pre) {
            Ok(count) => count,
            Err(status) => {
                return (status, 0, pre, Ghost(Output::None), pre, pre, Ghost(page@));
            },
        };
        let all: &[(u32, u128)] = &pairs;
        let pairs = &all[..count as usize];
        proof {
            assert(pairs@ == all@.take(count as int));
            proofs::lemma_assocs(input@, all@, count as nat);
            reveal(tsc_register);
            reveal(tsc_offset_property);
            proofs::lemma_vp_registers_kept(pre@, decode::header_vp(input@), kept);
            assert forall|k: int| 0 <= k < pairs@.len() implies V::known(
                #[trigger] pairs@[k].0 as nat,
            ) || page_registers().contains(pairs@[k].0 as nat) by {
                assert(pairs@[k] == assoc_at(input@, k));
            }
            assert forall|n: nat| dirty_name(n) implies #[trigger] V::known(n) by {
                assert(known_register(n));
            }
            assert(V::known(INTERRUPT_STATE as nat)) by {
                assert(known_register(INTERRUPT_STATE as nat));
            }
        }
        let (p, index) = (read_u64(input, 0), read_u32(input, 8));
        let (r, post, lin, out) = self.set_vp_registers(p, index, pairs, &mut page, me, pre);
        let ghost v = VpRef { partition: p as nat, index: index as nat };
        let ghost regs = decode::vp::written(lin@.vp(v), input@, count as nat);
        let ghost low = if decode::vp::has_run_page(lin@, v) {
            decode::vp::taken(page@, lin@.vp(v))
        } else {
            Map::empty()
        };
        let ghost call = Call::SetVpState {
            vp: v,
            regs: decode::vp::merged(lin@.vp(v), low, regs),
            activity: if regs.contains_key(INTERNAL_ACTIVITY_STATE as nat) {
                Activity::Active
            } else {
                lin@.vp(v).activity
            },
        };
        proof {
            proofs::lemma_vp_stage_a(pre@, lin@, v, me as nat);
            proofs::lemma_vp_registers_settle(pre@, lin@, decode::header_vp(input@), me as nat);
            assert forall|i: Inputs|
                i.page == input@ && call_code(i.rcx) == value(
                    SET_VP_REGISTERS,
                ) implies #[trigger] decode::vp::decode(lin@, i) == proofs::set_registers_call(
                lin@,
                i,
            ) by {
                proofs::lemma_set_registers_known(lin@, i);
            }
        }
        match r {
            Ok(()) => {
                proof {
                    proofs::lemma_pairs_valid::<V>(lin@.vp(v), input@, pairs@, count as nat);
                    decode::vp::lemma_written(lin@.vp(v), input@, count as nat);
                    decode::vp::lemma_merged(lin@.vp(v), low, regs);
                    assert(lin@.has_vp(v));
                    assert(low == taken::<V>(dirty(page@), lin@.vp(v)));
                    assert(regs == decode::vp::assocs(input@, count as nat));
                    assert(call == set_registers::<V>(lin@, v, regs_of(pairs@), dirty(page@)));
                    hv_spec::env::proofs::lemma_pool_moves_refl(post@);
                }
                (code::SUCCESS, 0, post, out, lin, post, Ghost(page@))
            },
            Err(e) => {
                let ghost failed = e == Error::Invalid(Reason::VpState);
                let ghost held = e == Error::Invalid(Reason::RegisterValue) || e == Error::Invalid(
                    Reason::Parameter,
                );
                proof {
                    if failed {
                        assert(lin@.has_vp(v) && decode::vp::dirty_wf(page@));
                        proofs::lemma_ran(lin@, lin@, call, Err(e));
                    } else if e == Error::Invalid(Reason::RegisterValue) {
                        assert(lin@.has_vp(v));
                        assert(low == taken::<V>(dirty(page@), lin@.vp(v)));
                        proofs::lemma_set_registers_refused::<V>(
                            lin@,
                            v,
                            input@,
                            count as nat,
                            pairs@,
                            page@,
                            low,
                            call,
                        );
                        proofs::lemma_ran(lin@, lin@, call, Err(e));
                    } else if e == Error::Invalid(Reason::Parameter) {
                        assert(lin@.has_vp(v));
                    } else {
                        proofs::lemma_ran(pre@, post@, call, Err(e));
                    }
                }
                let ghost after = if failed || held {
                    lin@
                } else {
                    post@
                };
                (status(e), 0, post, Ghost(Output::None), lin, Ghost(after), Ghost(page@))
            },
        }
    }
}

} // verus!
