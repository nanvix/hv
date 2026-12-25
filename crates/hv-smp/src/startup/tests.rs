// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{AllInHv, Cpu, InitSent, Outside, init_others};
use crate::x2apic::Icr;

/// hv's INIT, sent nowhere.
fn sent() -> InitSent {
    init_others(|_| ())
}

fn check(processors: &[u32], later: bool, cpus: &[Cpu]) -> Result<Option<AllInHv>, Outside> {
    super::check(sent(), processors, later, cpus)
}

const fn cpu(id: u32) -> Cpu {
    Cpu {
        id,
        online: true,
        guarded: true,
    }
}

/// hv sends the SDM's broadcast INIT to all but the sender (Vol. 3A Table 11-1).
#[test]
fn sends_every_other_processor_an_init() {
    let mut sent = None;
    init_others(|icr| sent = Some(icr));
    assert_eq!(sent, Some(Icr(0x000c_4500)));
}

/// The root starts only once every processor that the firmware lists is online in hv and guarded, a
/// parked SMT sibling too, and none can come later.
#[test]
fn lets_the_root_start_with_every_processor_in_hv() {
    let cpus = [cpu(0), cpu(4), cpu(1)];
    assert!(matches!(check(&[0, 1, 4], false, &cpus), Ok(Some(_))));
    assert_eq!(check(&[0, 1, 4], true, &cpus).err(), Some(Outside::Later));
    let outside = |processors: &[u32], cpus: &[Cpu]| check(processors, false, cpus).err();
    assert_eq!(outside(&[0, 1, 4, 5], &cpus), Some(Outside::Processor(5)));
    let sibling = Cpu {
        online: false,
        guarded: false,
        ..cpu(1)
    };
    let offline = [cpu(0), cpu(4), sibling];
    assert_eq!(outside(&[0, 1, 4], &offline), Some(Outside::Offline(2)));
    let sibling = Cpu {
        guarded: false,
        ..cpu(1)
    };
    let unguarded = [cpu(0), cpu(4), sibling];
    assert_eq!(outside(&[0, 1, 4], &unguarded), Some(Outside::Unguarded(2)));
}

/// Without VMX or SVM on the bootstrap processor, hv runs no root, so no CPU needs its guard, but
/// all have to come online.
#[test]
fn gives_no_root_where_the_bootstrap_processor_has_no_guard() {
    let bare = |id| Cpu {
        guarded: false,
        ..cpu(id)
    };
    assert!(matches!(
        check(&[0, 1], false, &[bare(0), bare(1)]),
        Ok(None)
    ));
    let offline = Cpu {
        online: false,
        ..bare(1)
    };
    let refused = check(&[0, 1], false, &[bare(0), offline]).err();
    assert_eq!(refused, Some(Outside::Offline(1)));
}
