// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::amdvi::command::{all, completion_wait};
use crate::amdvi::regs::{CONTROL, DEV_TAB, EFR, EFR2, PERF_OPT, PERF_OPT_EN};
use crate::amdvi::sim::{Sim, Word};
use crate::regs::sim::Pages;

/// EFR's IASup (bit 6), PCSup (bit 9), PerfOptSup (bit 45), vIommuSup (bit 55), HATS 11b (bits
/// 11:10), and EFR2's HTRangeIgnore (bit 11).
const IA_SUP: u64 = 1 << 6;
const PC_SUP: u64 = 1 << 9;
const PERF_OPT_SUP: u64 = 1 << 45;
const VIOMMU_SUP: u64 = 1 << 55;
const HATS_RESERVED: u64 = 3 << 10;
const HT_RANGE_IGNORE: u64 = 1 << 11;

/// Brings up `sim`'s IOMMU, with a 16-KByte window in its IVHD, with HATDis if `hat_dis`, with no
/// vIOMMU block in its function, with its device table at 0x40_0000, its command buffer in a page
/// of its own, whose COMPLETION_WAITs store to `word`, and its event log in another.
fn start<'a>(sim: &'a Sim, word: &Word, hat_dis: bool) -> Result<Unit<&'a Sim, Pages>, Refusal> {
    let (pages, frame) = Pages::one();
    let (log_page, log_frame) = Pages::one();
    core::mem::forget(log_page);
    let res = Resources {
        regs: Regs::new(sim, true),
        window: 0x4000,
        hat_dis,
        viommu: false,
        mem: pages,
        frame,
        // SAFETY: the page is host memory that the test leaks, so it stays mapped, and only the
        // simulated IOMMU writes it.
        log: unsafe { Log::new(log_frame as usize, log_frame) },
        store: word.store(),
    };
    // SAFETY: each test gives a fresh word to one IOMMU. The simulated IOMMU reads the page only
    // while hv submits, so dropping it frees nothing that it may fetch.
    unsafe { unit(res, 0x40_0000) }
}

/// A simulated IOMMU whose Extended Feature Registers read `efr` and `efr2`.
fn sim(efr: u64, efr2: u64) -> Sim {
    let sim = Sim::default();
    (&sim).write64(EFR, efr);
    (&sim).write64(EFR2, efr2);
    sim
}

#[test]
fn brings_an_iommu_up_and_invalidates_everything() {
    let sim = sim(IA_SUP, 0);
    let word = Word::alloc();
    let _unit = start(&sim, &word, false).unwrap();
    assert_eq!(sim.reg(DEV_TAB), regs::dev_tab(0x40_0000));
    assert_eq!(sim.reg(CONTROL) & 0x1005, 0x1005);
    assert_eq!(
        *sim.fetched.borrow(),
        [all(), completion_wait(word.addr(), 1)]
    );
    assert_eq!(word.get(), 1);
}

#[test]
fn refuses_an_iommu_before_writing_its_registers() {
    let cases = [
        (sim(IA_SUP, 0), true, Refusal::HatDisabled),
        (
            sim(IA_SUP | HATS_RESERVED, 0),
            false,
            Refusal::Hats { levels: None },
        ),
        (sim(0, 0), false, Refusal::NoInvalidateAll),
        (sim(IA_SUP, HT_RANGE_IGNORE), false, Refusal::HtRangeIgnore),
        (sim(IA_SUP | VIOMMU_SUP, 0), false, Refusal::Viommu),
        (
            sim(IA_SUP | PC_SUP, 0),
            false,
            Refusal::Window {
                efr: 0x8_0000,
                ivrs: 0x4000,
            },
        ),
    ];
    for (sim, hat_dis, refusal) in cases {
        assert_eq!(start(&sim, &Word::alloc(), hat_dis).err(), Some(refusal));
        assert_eq!((sim.reg(DEV_TAB), sim.reg(CONTROL)), (0, 0));
    }
    // Firmware left it on.
    let sim = sim(IA_SUP, 0);
    (&sim).write64(CONTROL, IOMMU_EN);
    assert_eq!(
        start(&sim, &Word::alloc(), false).err(),
        Some(Refusal::Enabled)
    );
    assert_eq!((sim.reg(DEV_TAB), sim.reg(CONTROL)), (0, IOMMU_EN));
}

#[test]
fn refuses_an_iommu_without_extended_features() {
    // EFRSup clear: whatever the registers at 0030h read, `Regs` takes no feature.
    let sim = sim(IA_SUP, 0);
    let regs = Regs::new(&sim, false);
    assert_eq!(
        check(&regs, 0x4000, false, false),
        Err(Refusal::NoInvalidateAll)
    );
    assert_eq!(check(&Regs::new(&sim, true), 0x4000, false, false), Ok(()));
    assert_eq!((sim.reg(DEV_TAB), sim.reg(CONTROL)), (0, 0));
}

#[test]
fn takes_an_iommu_with_the_viommu_only_with_its_block() {
    let iommu = sim(IA_SUP | VIOMMU_SUP, 0);
    let regs = Regs::new(&iommu, true);
    assert_eq!(check(&regs, 0x4000, false, false), Err(Refusal::Viommu));
    assert_eq!(check(&regs, 0x4000, false, true), Ok(()));
    // Without vIommuSup, a block changes nothing: hv keeps the regions that it enabled anyway.
    let plain = sim(IA_SUP, 0);
    assert_eq!(check(&Regs::new(&plain, true), 0x4000, false, true), Ok(()));
}

#[test]
fn clears_perf_opt_en_where_the_iommu_has_it() {
    // Firmware set PerfOptEn, as AMD recommends.
    let iommu = sim(IA_SUP | PERF_OPT_SUP, 0);
    (&iommu).write32(PERF_OPT, PERF_OPT_EN);
    let _unit = start(&iommu, &Word::alloc(), false).unwrap();
    assert_eq!(iommu.reg(PERF_OPT), 0);
    // Without PerfOptSup, the register is reserved, and hv doesn't write it.
    let iommu = sim(IA_SUP, 0);
    (&iommu).write32(PERF_OPT, PERF_OPT_EN);
    let _unit = start(&iommu, &Word::alloc(), false).unwrap();
    assert_eq!(iommu.reg(PERF_OPT), u64::from(PERF_OPT_EN));
}

#[test]
fn refuses_an_iommu_whose_perf_opt_en_stays_set() {
    let iommu = sim(IA_SUP | PERF_OPT_SUP, 0);
    iommu.perf_opt_stuck.set(true);
    assert_eq!(
        start(&iommu, &Word::alloc(), false).err(),
        Some(Refusal::PerfOpt)
    );
    // It refused the IOMMU before pointing it at the device table or turning it on.
    assert_eq!((iommu.reg(DEV_TAB), iommu.reg(CONTROL) & IOMMU_EN), (0, 0));
}

#[test]
fn says_why_it_refuses() {
    let lines = [
        (
            Refusal::Hats { levels: Some(3) },
            "its HATS gives 3 host translation levels, fewer than the 4 that hv needs",
        ),
        (
            Refusal::Window {
                efr: 0x8_0000,
                ivrs: 0x4000,
            },
            "its EFR gives a register window of 0x80000 bytes, where its IVHD gives 0x4000",
        ),
        (
            Refusal::Queue(queue::Error::Halted),
            "its command buffer: Halted",
        ),
    ];
    for (refusal, line) in lines {
        assert_eq!(refusal.to_string(), line);
    }
}
