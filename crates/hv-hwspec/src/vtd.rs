// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! DMA remapping in legacy mode (VT-d §3.4.2, §3.7, §3.15, §7.1.3, §9.1, §9.3, §9.8).
//!
//! The model covers requests with and without PASID with the Root Table Address Register in
//! legacy mode (RTADDR_REG.TTM = 00b), which blocks every request with PASID, second-stage I/O
//! read/write bits disabled (RTADDR_REG.SSIRWE = 0), and hardware that doesn't cache faulting
//! entries (CAP_REG.CM = 0) and sees table updates without write-buffer flushing
//! (CAP_REG.RWBF = 0, §6.8). Scalable mode, first-stage and nested translation, interrupt
//! remapping, and page requests are not modeled.

use crate::addr::*;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::table::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The capabilities of a remapping hardware unit that translation depends on (§11.4.2,
/// §11.4.3).
pub struct VtdCaps {
    /// The host address width, HAW: bits 63:HAW of table pointers, and bits 51:HAW of
    /// second-stage entries, are reserved.
    pub haw: u64,
    /// The maximum guest address width: CAP_REG.MGAW (bits 21:16) plus one.
    pub mgaw: u64,
    /// CAP_REG.SAGAW (bits 12:8): bit 1 is 39-bit (3-level), 2 is 48-bit (4-level), and 3 is
    /// 57-bit (5-level) second-stage translation.
    pub sagaw: u64,
    /// CAP_REG.SSLPS bits 0 and 1 (bits 34 and 35): 2-MByte and 1-GByte pages.
    pub page_2m: bool,
    pub page_1g: bool,
    /// CAP_REG.ND (bits 2:0): domain IDs are 4 + 2 * ND bits wide.
    pub nd: u64,
    /// ECAP_REG.PT: the pass-through translation type.
    pub pass_through: bool,
    /// ECAP_REG.DT: device-TLBs, which translation type 01b serves.
    pub device_tlb: bool,
    /// ECAP_REG.SC: bit 11 of a second-stage leaf is the snoop control (SNP) rather than reserved.
    pub snoop_control: bool,
    /// CAP_REG.PSI (bit 39): page-selective-within-domain IOTLB invalidation.
    pub psi: bool,
    /// CAP_REG.MAMV (bits 53:48): the largest address mask that page-selective invalidation
    /// supports.
    pub mamv: u64,
    /// CAP_REG.DRD and CAP_REG.DWD (bits 55 and 54): the unit drains reads and writes when an
    /// IOTLB invalidation asks it to.
    pub drd: bool,
    pub dwd: bool,
    /// VER_REG.MAX (bits 7:4): the major version of the architecture that the unit implements.
    pub major_version: u64,
}

/// The capabilities of a remapping hardware unit, from its DMAR entry and its registers: the
/// DMAR's host address width field `haw_field`, which is HAW minus one (§8.1), VER_REG `ver`,
/// CAP_REG `cap`, and ECAP_REG `ecap` (§11.4.1 to §11.4.3).
pub open spec fn vtd_caps(haw_field: u8, ver: u32, cap: u64, ecap: u64) -> VtdCaps {
    VtdCaps {
        haw: (haw_field + 1) as u64,
        mgaw: (bits(cap, 21, 16) + 1) as u64,
        sagaw: bits(cap, 12, 8),
        page_2m: bit(cap, 34),
        page_1g: bit(cap, 35),
        nd: bits(cap, 2, 0),
        pass_through: bit(ecap, 6),
        device_tlb: bit(ecap, 2),
        snoop_control: bit(ecap, 7),
        psi: bit(cap, 39),
        mamv: bits(cap, 53, 48),
        drd: bit(cap, 55),
        dwd: bit(cap, 54),
        major_version: bits(ver as u64, 7, 4),
    }
}

/// A context entry: the low and high 64 bits of a 128-bit entry (§9.3).
pub struct ContextEntry {
    pub lo: u64,
    pub hi: u64,
}

/// The address of entry `index` of the table at `table`: 256 entries of 16 bytes (§9.1, §9.3).
pub open spec fn entry16_addr(table: PhysAddr, index: u64) -> PhysAddr {
    (table & mask(51, 12)) | ((index & 0xff) << 4)
}

/// Whether a root entry, the 128-bit pair (`lo`, `hi`), is present and sets no reserved bit:
/// bits 11:1, bits 63:HAW, and bits 127:64 (§9.1).
pub open spec fn root_entry_valid(caps: VtdCaps, lo: u64, hi: u64) -> bool {
    bit(lo, 0) && lo & mask(11, 1) == 0 && lo >> caps.haw == 0 && hi == 0
}

/// The translation type: bits 3:2 (§9.3).
pub open spec fn context_tt(ctx: ContextEntry) -> u64 {
    bits(ctx.lo, 3, 2)
}

/// The address width: bits 66:64 (§9.3).
pub open spec fn context_aw(ctx: ContextEntry) -> u64 {
    bits(ctx.hi, 2, 0)
}

/// The domain identifier: bits 87:72 (§9.3).
pub open spec fn context_did(ctx: ContextEntry) -> u64 {
    bits(ctx.hi, 23, 8)
}

/// Whether a present context entry sets a reserved bit: bits 11:4, bit 71, bits 127:88, the
/// domain-ID bits beyond the supported width, and, unless the entry is pass-through, which
/// ignores it, bits 63:HAW of the second-stage pointer (§9.3).
pub open spec fn context_reserved_bit_set(caps: VtdCaps, ctx: ContextEntry) -> bool {
    let did_width = 4 + 2 * caps.nd;
    ||| ctx.lo & mask(11, 4) != 0
    ||| bit(ctx.hi, 7)
    ||| ctx.hi & mask(63, 24) != 0
    ||| did_width < 16 && ctx.hi & mask(23, (8 + did_width) as u64) != 0
    ||| context_tt(ctx) != 2 && ctx.lo >> caps.haw != 0
}

/// Whether the hardware supports a context entry's address width and translation type (§9.3).
pub open spec fn context_supported(caps: VtdCaps, ctx: ContextEntry) -> bool {
    let tt = context_tt(ctx);
    let aw = context_aw(ctx);
    &&& 1 <= aw <= 3 && bit(caps.sagaw, aw)
    &&& tt == 0 || (tt == 1 && caps.device_tlb) || (tt == 2 && caps.pass_through)
}

/// Whether a context entry is present, sets no reserved bit, and is supported.
pub open spec fn context_entry_valid(caps: VtdCaps, ctx: ContextEntry) -> bool {
    bit(ctx.lo, 0) && !context_reserved_bit_set(caps, ctx) && context_supported(caps, ctx)
}

/// The context entry for requester `source_id` in the root table at `rta`: the root entry for
/// its bus locates a context table, and the device and function select the entry (§3.4.2).
/// `None` means that the hardware blocks every request from `source_id` (Table 30: LRT.2,
/// LRT.3, LCT.2, LCT.3, LCT.4.1, LCT.4.2).
pub open spec fn context_entry(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    source_id: u16,
) -> Option<ContextEntry> {
    let root = entry16_addr(rta, (source_id >> 8) as u64);
    let at = entry16_addr(mem(root), (source_id & 0xff) as u64);
    let ctx = ContextEntry { lo: mem(at), hi: mem((at + 8) as u64) };
    if root_entry_valid(caps, mem(root), mem((root + 8) as u64)) && context_entry_valid(caps, ctx) {
        Some(ctx)
    } else {
        None
    }
}

/// The kind of a DMA request (§3.7.1).
pub enum DmaKind {
    Read,
    Write,
    /// An atomic operation, which needs both read and write permission.
    Atomic,
}

/// A DMA request.
pub struct DmaRequest {
    /// The requester ID: bus in bits 15:8, device in bits 7:3, and function in bits 2:0 (§3.4.1).
    pub source_id: u16,
    pub addr: DmaAddr,
    pub kind: DmaKind,
    /// A translated request, which carries an address that a device-TLB already translated
    /// (§4.1.3), rather than an untranslated one.
    pub translated: bool,
    /// A request with PASID: it carries a PASID TLP prefix (§3.1).
    pub pasid: bool,
}

/// Whether a second-stage entry is present: it grants read or write permission (§3.7).
pub open spec fn ss_present(entry: u64) -> bool {
    entry & 3 != 0
}

/// Whether a present second-stage entry at `level` maps a page: an SS-PTE, or an SS-PDE or
/// SS-PDPE with PS (bit 7) set.
pub open spec fn ss_is_leaf(entry: u64, level: nat) -> bool {
    level == 1 || ((level == 2 || level == 3) && bit(entry, 7))
}

/// Whether a present second-stage entry at `level` sets a reserved bit (§3.7, Tables 41 to 47):
/// bits 51:HAW; IW (bit 62); bit 11 of non-leaf entries, and of leaves without snoop control;
/// PS of SS-PML5Es and SS-PML4Es; large pages without support; and bits 29:12 and 20:12 of
/// 1-GByte and 2-MByte leaves.
pub open spec fn ss_reserved_bit_set(caps: VtdCaps, entry: u64, level: nat) -> bool {
    ||| caps.haw < 52 && entry & mask(51, caps.haw) != 0
    ||| bit(entry, 62)
    ||| !ss_is_leaf(entry, level) && (bit(entry, 11) || (level >= 4 && bit(entry, 7)))
    ||| ss_is_leaf(entry, level) && bit(entry, 11) && !caps.snoop_control
    ||| level == 3 && bit(entry, 7) && (!caps.page_1g || entry & mask(29, 12) != 0)
    ||| level == 2 && bit(entry, 7) && (!caps.page_2m || entry & mask(20, 12) != 0)
}

/// The permissions of one second-stage entry: bit 0 read and bit 1 write. DMA has no execute
/// permission.
pub open spec fn ss_entry_perms(entry: u64) -> Perms {
    Perms { read: bit(entry, 0), write: bit(entry, 1), execute: false }
}

/// A translation of a page of DMA addresses: what an IOTLB entry caches (§6.2.4).
pub struct SsTranslation {
    pub page: PhysAddr,
    pub size: PageSize,
    /// The permissions of every entry used, ANDed.
    pub perms: Perms,
}

/// The translation of `addr` that continues in the second-stage table at `table`, at `level`,
/// with the permissions of the entries above it; `None` if an entry used is not present or sets
/// a reserved bit (§3.7).
pub open spec fn ss_walk_from(
    mem: PhysMem,
    caps: VtdCaps,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
) -> Option<SsTranslation>
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let perms = perms.and(ss_entry_perms(entry));
    let size = PageSize::from_level(level);
    if level == 0 || !ss_present(entry) || ss_reserved_bit_set(caps, entry, level) {
        None
    } else if ss_is_leaf(entry, level) {
        Some(SsTranslation { page: entry & mask(51, size.shift()), size, perms })
    } else {
        ss_walk_from(mem, caps, addr, (level - 1) as nat, entry & mask(51, 12), perms)
    }
}

/// The input-address width of second-stage translation with context entry `ctx`:
/// min(MGAW, AGAW), where the adjusted guest address width AGAW is 30 + 9 * AW (§3.7, §9.3).
pub open spec fn input_width(caps: VtdCaps, ctx: ContextEntry) -> u64 {
    let agaw = (30 + 9 * context_aw(ctx)) as u64;
    if caps.mgaw < agaw {
        caps.mgaw
    } else {
        agaw
    }
}

/// The translation of an untranslated request to `addr` from a device with context entry
/// `ctx`, or `None` if the request is blocked (§3.7, §3.9; Table 30: LGN.1.1, LGN.1.3, LSS.2).
/// Pass-through maps each address below 2^HAW to itself. Otherwise the address must be below
/// 2^input_width, and translation starts at the second-stage pointer with AW + 2 levels.
pub open spec fn ss_translate(
    mem: PhysMem,
    caps: VtdCaps,
    ctx: ContextEntry,
    addr: DmaAddr,
) -> Option<SsTranslation> {
    let identity = Perms { read: true, write: true, execute: false };
    if context_tt(ctx) == 2 {
        if addr >> caps.haw == 0 {
            Some(
                SsTranslation {
                    page: addr & mask(63, 12),
                    size: PageSize::Size4K,
                    perms: identity,
                },
            )
        } else {
            None
        }
    } else if addr >> input_width(caps, ctx) != 0 {
        None
    } else {
        ss_walk_from(mem, caps, addr, (context_aw(ctx) + 2) as nat, ctx.lo, Perms::all())
    }
}

/// Whether `addr` is in the interrupt address range, FEE00000H to FEEFFFFFH (§3.15).
pub open spec fn in_interrupt_range(addr: u64) -> bool {
    addr >> 20 == 0xfee
}

/// What a DMA request does.
pub enum DmaOutcome {
    /// It accesses memory at this physical address.
    Access(PhysAddr),
    /// Its address is in the interrupt address range: a single-DWORD write is an interrupt
    /// request, and any other request is blocked. Neither accesses memory (§3.15).
    InterruptRange,
    /// It's blocked, and may be reported as a fault (§7.1).
    Blocked,
}

/// Whether permissions `perms` allow a request of `kind` (§3.7.1).
pub open spec fn dma_allows(perms: Perms, kind: DmaKind) -> bool {
    match kind {
        DmaKind::Read => perms.read,
        DmaKind::Write => perms.write,
        DmaKind::Atomic => perms.read && perms.write,
    }
}

/// The outcome of untranslated request `req` through translation `t` of its address: it's
/// blocked if `t` doesn't permit it or if the translated address is in the interrupt address
/// range (Table 30: LGN.2, LGN.3, LGN.4).
pub open spec fn outcome_through(req: DmaRequest, t: SsTranslation) -> DmaOutcome {
    let pa = t.page | t.size.offset(req.addr);
    if dma_allows(t.perms, req.kind) && !in_interrupt_range(pa) {
        DmaOutcome::Access(pa)
    } else {
        DmaOutcome::Blocked
    }
}

/// The outcome of request `req` from a device with context entry `ctx`, where `t` translates
/// its address (Table 30: RTA.2, LCT.5, LGN.1.2, LGN.4). A request with PASID is blocked (see
/// `dma_outcome`). An untranslated request without PASID to the interrupt address range doesn't
/// use `t` (§3.15). A translated request bypasses translation and is allowed only with
/// translation type 01b.
pub open spec fn dma_outcome_with(
    caps: VtdCaps,
    ctx: ContextEntry,
    req: DmaRequest,
    t: Option<SsTranslation>,
) -> DmaOutcome {
    if req.pasid {
        DmaOutcome::Blocked
    } else if !req.translated && in_interrupt_range(req.addr) {
        DmaOutcome::InterruptRange
    } else if req.translated {
        if context_tt(ctx) == 1 && req.addr >> caps.haw == 0 && !in_interrupt_range(req.addr) {
            DmaOutcome::Access(req.addr)
        } else {
            DmaOutcome::Blocked
        }
    } else if t is Some {
        outcome_through(req, t->0)
    } else {
        DmaOutcome::Blocked
    }
}

/// The outcome of request `req` to the remapping hardware unit whose root table is at `rta`.
/// Legacy mode blocks a request with PASID, untranslated, a translation request, or translated,
/// whatever its source-id, address, and context entry, as an Unsupported Request (Table 30:
/// RTA.2, fault reason 31h, which no FPD bit suppresses). No capability bit changes that, and
/// one to the interrupt address range isn't an interrupt request, since only requests without
/// PASID are (§3.15).
pub open spec fn dma_outcome(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    req: DmaRequest,
) -> DmaOutcome {
    if req.pasid {
        DmaOutcome::Blocked
    } else if !req.translated && in_interrupt_range(req.addr) {
        DmaOutcome::InterruptRange
    } else {
        match context_entry(mem, caps, rta, req.source_id) {
            None => DmaOutcome::Blocked,
            Some(ctx) => dma_outcome_with(caps, ctx, req, ss_translate(mem, caps, ctx, req.addr)),
        }
    }
}

} // verus!
