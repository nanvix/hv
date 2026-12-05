use std::io::Write;
use std::path::Path;
use std::{env, fs, process};

use flate2::Compression;
use flate2::write::GzEncoder;
use tar::{Builder, EntryType, Header};

use hv_bm::state::{End, Outcome, State, StepResult};

use super::{check_state, check_sum, unpack};
use crate::qemu::scenario::Ladder;

/// A run that ended `end`, whose steps `probe` and `hv` ended `probe` and `hv`.
fn state(end: Option<End>, probe: Outcome, hv: Outcome) -> State {
    let mut state = State::new("rehearsal", 0);
    state.end = end;
    let result = |step: &str, result, reason: Option<&str>| StepResult {
        step: step.to_owned(),
        result,
        boots: vec![0],
        reason: reason.map(str::to_owned),
    };
    state.results = vec![
        result("probe", probe, None),
        result("hv", hv, Some("hv refuses to start: the host bridge")),
    ];
    state
}

#[test]
fn a_ladders_run_ends_as_the_scenario_says() {
    let expected = Ladder {
        end: End::PlanDone,
        steps: [("probe", Outcome::Passed), ("hv", Outcome::Failed)]
            .map(|(step, outcome)| (step.to_owned(), outcome))
            .into(),
    };
    let done = Some(End::PlanDone);
    check_state(&state(done, Outcome::Passed, Outcome::Failed), &expected).unwrap();
    let error = |state| check_state(&state, &expected).unwrap_err().to_string();
    let running = error(state(None, Outcome::Passed, Outcome::Failed));
    assert!(
        running.contains("ended not yet, not plan-done"),
        "{running}"
    );
    let budget = error(state(Some(End::Budget), Outcome::Passed, Outcome::Failed));
    assert!(budget.contains("ended budget"), "{budget}");
    // A step's result says why it ended so.
    let passed = error(state(done, Outcome::Passed, Outcome::Passed));
    assert!(passed.contains("hv ended passed, not failed"), "{passed}");
    let hung = error(state(done, Outcome::Hung, Outcome::Failed));
    assert!(hung.contains("probe ended hung, not passed"), "{hung}");
    let mut missing = state(done, Outcome::Passed, Outcome::Failed);
    missing.results.pop();
    let missing = error(missing);
    assert!(missing.contains("no result for the step hv"), "{missing}");
}

#[test]
fn the_bundle_must_match_its_sum() {
    let dir = env::temp_dir().join(format!("hv-xtask-ladder-sum-{}", process::id()));
    fs::create_dir_all(&dir).unwrap();
    let (bundle, sum) = (dir.join("rehearsal.tar.gz"), dir.join("rehearsal.sha256"));
    fs::write(&bundle, "abc").unwrap();
    // `sha256sum`'s line for FIPS 180-2's first example.
    let abc = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    fs::write(&sum, format!("{abc}  rehearsal.tar.gz\n")).unwrap();
    check_sum(&bundle, &sum).unwrap();
    fs::write(&bundle, "abd").unwrap();
    assert!(check_sum(&bundle, &sum).is_err());
    // The guest wrote the sum too, which can't be much longer than sha256sum's line.
    fs::write(&bundle, "abc").unwrap();
    fs::write(
        &sum,
        format!("{abc}  rehearsal.tar.gz\n{}", " ".repeat(1 << 10)),
    )
    .unwrap();
    let error = check_sum(&bundle, &sum).unwrap_err().to_string();
    assert!(error.contains("more than 1024 bytes"), "{error}");
    fs::remove_dir_all(&dir).unwrap();
}

/// A bundle in `dir` whose members are `members`: each a path, a type, and a regular file's text.
fn bundle(dir: &Path, members: &[(&str, EntryType, &str)]) -> std::path::PathBuf {
    let path = dir.join("bundle.tar.gz");
    let file = fs::File::create(&path).unwrap();
    let mut builder = Builder::new(GzEncoder::new(file, Compression::default()));
    for (name, kind, text) in members {
        let mut header = Header::new_gnu();
        header.set_entry_type(*kind);
        header.set_mode(0o644);
        header.set_size(text.len() as u64);
        if *kind == EntryType::Symlink {
            header.set_link_name("/etc/passwd").unwrap();
        }
        builder
            .append_data(&mut header, name, text.as_bytes())
            .unwrap();
    }
    builder.into_inner().unwrap().finish().unwrap();
    path
}

#[test]
fn a_bundle_unpacks_only_its_runs_files_and_directories() {
    let dir = env::temp_dir().join(format!("hv-xtask-ladder-unpack-{}", process::id()));
    fs::remove_dir_all(&dir).ok();
    fs::create_dir_all(&dir).unwrap();
    let good = [
        ("rehearsal/plan.toml", EntryType::Regular, "format = 1\n"),
        ("rehearsal/boot", EntryType::Directory, ""),
    ];
    let to = dir.join("good");
    fs::create_dir_all(&to).unwrap();
    unpack(&bundle(&dir, &good), "rehearsal", &to, 1 << 20).unwrap();
    assert_eq!(
        fs::read_to_string(to.join("rehearsal/plan.toml")).unwrap(),
        "format = 1\n"
    );
    // The guest wrote the bundle: a link, a FIFO, another run's file, or a way out is refused,
    // with nothing written.
    for (name, kind) in [
        ("rehearsal/state.json", EntryType::Symlink),
        ("rehearsal/plan.toml", EntryType::Fifo),
        ("other/plan.toml", EntryType::Regular),
        ("plan.toml", EntryType::Regular),
    ] {
        let to = dir.join("bad");
        let members = [good[0], (name, kind, "")];
        let error = unpack(&bundle(&dir, &members), "rehearsal", &to, 1 << 20).unwrap_err();
        assert!(!to.exists(), "{name}: {error:#}");
    }
    // Nor may its stream outgrow the limit, here with its second header.
    let to = dir.join("big");
    let error = unpack(&bundle(&dir, &good), "rehearsal", &to, 1 << 10).unwrap_err();
    assert!(
        format!("{error:#}").contains("more than its limit"),
        "{error:#}"
    );
    assert!(!to.exists());
    // Nor may a gzip trailer be wrong, the bundle's own or a later member's, which tar never reads.
    let mut second = GzEncoder::new(Vec::new(), Compression::default());
    second.write_all(&[0; 512]).unwrap();
    let second = second.finish().unwrap();
    let whole = fs::read(bundle(&dir, &good)).unwrap();
    for mut data in [whole.clone(), [whole, second].concat()] {
        let crc = data.len() - 8;
        data[crc] ^= 1;
        let path = dir.join("corrupt.tar.gz");
        fs::write(&path, data).unwrap();
        let to = dir.join("corrupt");
        fs::create_dir_all(&to).unwrap();
        let error = format!(
            "{:#}",
            unpack(&path, "rehearsal", &to, 1 << 20).unwrap_err()
        );
        assert!(error.contains("doesn't end whole"), "{error}");
        assert!(fs::read_dir(&to).unwrap().next().is_none());
    }
    fs::remove_dir_all(&dir).unwrap();
}
