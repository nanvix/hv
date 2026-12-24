// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// No intercept of hv-virt's.
const NONE: Intercepts = Intercepts {
    external_interrupt: false,
    nmi: false,
    hlt: false,
    mwait: false,
    monitor: false,
    pause: false,
    wbinvd: false,
    rdpmc: false,
    cr8: false,
    exceptions: 0,
};

/// The word with bits `bits` set, numbered as in Table B-1.
fn word(bits: &[u32]) -> u32 {
    bits.iter().fold(0, |w, bit| w | (1 << bit))
}

#[test]
fn every_vmcb_intercepts_what_no_guest_may_run() {
    let v = Vectors::of(NONE, true);
    // 00Ch: SMI (2), INIT (3), CPUID (18), INVD (22), INVLPGA (26), IOIO_PROT (27), MSR_PROT
    // (28), and shutdown (31).
    assert_eq!(v.misc1, word(&[2, 3, 18, 22, 26, 27, 28, 31]));
    // 010h: VMRUN to SKINIT (0 to 6), ICEBP (8), XSETBV (13), and RDPRU (14).
    assert_eq!(v.misc2, word(&[0, 1, 2, 3, 4, 5, 6, 8, 13, 14]));
    // 014h: INVLPGB (0).
    assert_eq!(v.misc3, word(&[0]));
    assert_eq!((v.cr, v.dr, v.exceptions), (0, 0, 0));
}

#[test]
fn a_cpu_without_invlpgb_keeps_its_intercept_clear() {
    let (with, without) = (Vectors::of(NONE, true), Vectors::of(NONE, false));
    assert_eq!(without.misc3, 0);
    assert_eq!(
        Vectors {
            misc3: with.misc3,
            ..without
        },
        with
    );
}

/// Each intercept alone, as a setter, and the bits that it adds to `NONE`'s vectors.
type Case = (fn(&mut Intercepts), [u32; 4]);

#[test]
fn each_intercept_sets_its_own_bits() {
    let none = Vectors::of(NONE, true);
    // The bits by word: CR accesses (000h), exceptions (008h), 00Ch, and 010h.
    let cases: [Case; 10] = [
        (|x| x.external_interrupt = true, [0, 0, word(&[0]), 0]),
        (|x| x.nmi = true, [0, 0, word(&[1]), 0]),
        (|x| x.rdpmc = true, [0, 0, word(&[15]), 0]),
        (|x| x.pause = true, [0, 0, word(&[23]), 0]),
        (|x| x.hlt = true, [0, 0, word(&[24]), 0]),
        (|x| x.wbinvd = true, [0, 0, 0, word(&[9])]),
        (|x| x.monitor = true, [0, 0, 0, word(&[10])]),
        (|x| x.mwait = true, [0, 0, 0, word(&[11])]),
        // CR8's reads (bit 8) and writes (bit 24).
        (|x| x.cr8 = true, [word(&[8, 24]), 0, 0, 0]),
        // #UD (6) and #PF (14).
        (|x| x.exceptions = word(&[6, 14]), [0, word(&[6, 14]), 0, 0]),
    ];
    for (set, bits) in cases {
        let mut x = NONE;
        set(&mut x);
        let v = Vectors::of(x, true);
        let added = [
            v.cr,
            v.exceptions,
            v.misc1 ^ none.misc1,
            v.misc2 ^ none.misc2,
        ];
        assert_eq!(added, bits, "{x:?}");
        assert_eq!((v.dr, v.misc3), (0, none.misc3), "{x:?}");
    }
}

#[test]
fn icebp_exits_whether_or_not_db_does() {
    // ICEBP is bit 8 of 010h, and #DB is exception vector 1.
    let mut x = NONE;
    x.exceptions = word(&[1]);
    let with = Vectors::of(x, true);
    assert_eq!(with.misc2 & word(&[8]), word(&[8]));
    assert_eq!(with.misc2, Vectors::of(NONE, true).misc2);
}

#[test]
fn reserved_exception_intercepts_stay_clear() {
    let all = Vectors::of(
        Intercepts {
            exceptions: u32::MAX,
            ..NONE
        },
        true,
    );
    // Vector 2 stands for NMIs, which exit by their own intercept, and nothing raises vector 9.
    assert_eq!(all.exceptions, !word(&[2, 9]));
    assert_eq!(all.misc1 & word(&[1]), 0);
}

#[test]
fn a_childs_vectors_intercept_what_every_child_needs() {
    let child = Vectors::of(NONE.for_child(), true);
    let none = Vectors::of(NONE, true);
    // INTR, NMI, RDPMC, and HLT; CR8's reads and writes; #DB, #AC, and #MC; and MONITOR and MWAIT.
    assert_eq!(child.misc1 ^ none.misc1, word(&[0, 1, 15, 24]));
    assert_eq!(child.cr, word(&[8, 24]));
    assert_eq!(child.exceptions, word(&[1, 17, 18]));
    assert_eq!(child.misc2 ^ none.misc2, word(&[10, 11]));
}
