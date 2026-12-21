// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::fs;
use std::path::Path;

use arbitrary::{Arbitrary, Unstructured};
use hv_abi_verus::register::register_name::RIP;
use hv_partition::partition::TSC_OFFSET;

use super::*;

#[test]
fn every_seed_decodes_into_its_input() {
    for (name, input) in seeds() {
        let bytes = input.to_bytes();
        let decoded = Input::arbitrary_take_rest(Unstructured::new(&bytes)).unwrap();
        assert_eq!(decoded, input, "{name}");
    }
}

#[test]
fn the_seed_corpus_is_up_to_date() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/vmcall");
    for (name, input) in seeds() {
        let file = fs::read(dir.join(name)).ok();
        assert_eq!(
            file,
            Some(input.to_bytes()),
            "corpus/vmcall/{name} is stale: `cargo run --manifest-path fuzz/Cargo.toml \
             --no-default-features --example seeds` writes it"
        );
    }
}

#[test]
fn every_seed_runs() {
    for (_, input) in seeds() {
        run(input);
    }
}

/// Runs `f` on hv at boot, with 4 slots and a pool of 16 frames that holds 8, on a platform without
/// stage B.
fn with_hv(f: impl FnOnce(&mut Hv, &Handles)) {
    let ram = Ram::new(HIGH_RAM.end);
    let (table, handles) = boot(&ram, 3, 15, 8, false);
    let mut hv = Hv {
        table,
        pages: BTreeMap::new(),
        stopped: false,
        stage_b: false,
        stage_b_children: BTreeSet::new(),
        empty_destinations: BTreeMap::new(),
    };
    f(&mut hv, &handles);
    drop(hv);
}

#[test]
fn an_answer_wakes_only_the_childs_vps_and_names_none_only_if_none_wakes() {
    let wake = |vps: &[u32]| {
        let mut wake = WakeSet::default();
        for vp in vps {
            wake.0[*vp as usize / 8] |= 1 << (vp % 8);
        }
        wake
    };
    let answer = |wake, empty| Answer { wake, empty };
    let vps = [0, 3, 200, 201, 202, 203, 204, 205, 255];
    // The 9th VP takes the 1st's bit.
    let some = outcome(vps.into_iter(), answer(0b1000_0101, true));
    assert_eq!(some, (wake(&[0, 200, 205, 255]), false));
    let none = outcome(vps.into_iter(), answer(0, false));
    assert_eq!(none, (WakeSet::default(), false));
    let empty = outcome(vps.into_iter(), answer(0, true));
    assert_eq!(empty, (WakeSet::default(), true));
    let childless = outcome([].into_iter(), answer(0xff, false));
    assert_eq!(childless, (WakeSet::default(), true));
}

/// A VMCALL from ring 0 of the call with code `code`, well formed but for `reps`, with its input
/// page at frame 0x10, which starts with `input`, and its output page at frame 0x11.
fn call(code: CallCode, reps: Option<(u16, u16)>, input: Vec<u64>) -> Vmcall {
    Vmcall {
        control: Control::Call {
            code: Code::Any(code.0),
            flip_fast: false,
            reps,
        },
        rdx: Register::Page(Frame::Ram(0x10)),
        r8: Register::Page(Frame::Ram(0x11)),
        privilege: Privilege::Kernel,
        input,
        deadline: None,
        faults: None,
        answer: Answer::default(),
    }
}

#[test]
fn only_user_mode_gets_ud_and_only_dispatch_vp_goes_to_the_world_switch() {
    with_hv(|hv, handles| {
        let user = Vmcall {
            privilege: Privilege::Above(2),
            ..call(CallCode::CREATE_PARTITION, None, Vec::new())
        };
        assert!(vmcall(hv, handles, &user));
        assert!(hv.table.get_property(1, TSC_OFFSET).is_err());
        let dispatch = Vmcall {
            rdx: Register::Small(1),
            r8: Register::Small(2),
            ..call(CallCode::DISPATCH_VP, None, Vec::new())
        };
        assert!(vmcall(hv, handles, &dispatch));
    });
}

#[test]
fn create_partition_names_the_child_and_get_property_reads_it() {
    with_hv(|hv, handles| {
        let create = call(CallCode::CREATE_PARTITION, None, Vec::new());
        assert!(vmcall(hv, handles, &create));
        assert_eq!(u64::from_le_bytes(hv.read(0x11, 0)), 1);
        let input = vec![1, u64::from(TSC_OFFSET)];
        let get = call(CallCode::GET_PARTITION_PROPERTY, None, input);
        assert!(vmcall(hv, handles, &get));
        assert_eq!(u64::from_le_bytes(hv.read(0x11, 0)), 0);
    });
}

#[test]
fn a_rep_call_that_continues_runs_again_until_its_reps_are_done() {
    with_hv(|hv, handles| {
        let deposit = Vmcall {
            deadline: Some(0),
            ..call(
                CallCode::DEPOSIT_MEMORY,
                Some((3, 0)),
                vec![0, 0x20, 0x21, 0x22],
            )
        };
        assert!(vmcall(hv, handles, &deposit));
        assert!((0x20..0x23).all(|frame| !hv.table.root_ram(frame)));
    });
}

#[test]
fn a_drain_that_times_out_stops_hv() {
    with_hv(|hv, handles| {
        let deposit = Vmcall {
            faults: Some(Faults {
                drain_times_out: true,
                ..Faults::default()
            }),
            ..call(CallCode::DEPOSIT_MEMORY, Some((1, 0)), vec![0, 0x20])
        };
        assert!(!vmcall(hv, handles, &deposit));
    });
}

#[test]
fn vp_calls_run_on_the_table() {
    with_hv(|hv, handles| {
        let vps = |hv: &Hv| hv.table.partition_counts(1).map(|counts| counts.vps);
        assert!(vmcall(
            hv,
            handles,
            &call(CallCode::CREATE_PARTITION, None, Vec::new())
        ));
        // VP 0 of child 1, with its run page in root frames 0x30 and 0x31.
        let create = call(CallCode::CREATE_VP, None, vec![1, 0, 0x30, 0x31]);
        assert!(vmcall(hv, handles, &create));
        assert_eq!(vps(hv), Some(1));
        // One register, RIP, set to 1000h and read back as 16 bytes: the second word is VP 0, then
        // a count of 1.
        let (count, rip) = (1 << 32, u64::from(RIP.0));
        let set = call(
            CallCode::SET_VP_REGISTERS,
            None,
            vec![1, count, rip, 0, 0x1000, 0],
        );
        assert!(vmcall(hv, handles, &set));
        let get = call(CallCode::GET_VP_REGISTERS, None, vec![1, count, rip]);
        assert!(vmcall(hv, handles, &get));
        assert_eq!(u128::from_le_bytes(hv.read(0x11, 0)), 0x1000);
        let delete = Vmcall {
            rdx: Register::Small(1),
            r8: Register::Small(0),
            ..call(CallCode::DELETE_VP, None, Vec::new())
        };
        assert!(vmcall(hv, handles, &delete));
        assert_eq!(vps(hv), Some(0));
    });
}
