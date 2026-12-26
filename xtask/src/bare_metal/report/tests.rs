// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use std::path::PathBuf;
use std::{env, fs, process};

use hv_bm_format::bootinfo::tco;
use hv_bm_format::prevlog::{CAPACITY, HEADER, MAGIC, PAGES, SIZE, VERSION};

use super::super::bundle::Bundle;
use super::super::hvlog::{self, Source};
use super::super::predict::Comparison;
use super::super::watchdog::tests::boot as tco_record;
use super::{comparison, cpus, facts, markdown, write};

const PLAN: &str = r#"
format = 1
run = "lab-a-001"
budget_minutes = 90
max_boots = 24

[[step]]
name = "probe"
stage = "native"
tests = ["probe"]
timeout_minutes = 10

[[step]]
name = "hv-release"
stage = "hv"
variant = "release"
tests = ["root-checks"]
timeout_minutes = 15

[[step]]
name = "crash-replay"
stage = "hv"
variant = "test-crash"
expect = "panic-then-replay"
timeout_minutes = 10

[[step]]
name = "hv-debug"
stage = "hv"
variant = "debug"
timeout_minutes = 15
"#;

/// A run that stopped in its third step, after a probe that passed and a boot of hv whose root
/// found no network.
const STATE: &str = r#"{ "format": 1, "run": "lab-a-002", "boots": 3, "step": 2, "attempt": 0,
  "test": 0, "step_boots": [2], "status": "launched", "end": null, "results": [
    { "step": "probe", "result": "passed", "boots": [0], "reason": null },
    { "step": "hv-release", "result": "failed", "boots": [1],
      "reason": "root-checks: eth0 (02:00:00:aa:bb:cc) got no address" } ] }"#;

/// A bundle in a scratch directory of the test's own.
fn bundle(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = env::temp_dir().join(format!("hv-xtask-bare-metal-{test}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    for (path, text) in files {
        let path = dir.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    dir
}

#[test]
fn reports_each_step_with_its_result() {
    let dir = bundle("steps", &[("plan.toml", PLAN), ("state.json", STATE)]);
    let bundle = Bundle::load(&dir).unwrap();
    let facts = facts(&bundle);
    let results: Vec<_> = (facts.steps.iter())
        .map(|step| (step.result, step.boots))
        .collect();
    let expected = [
        ("passed", &[0][..]),
        ("failed", &[1]),
        ("launched", &[2]),
        ("not run", &[]),
    ];
    assert_eq!(results, expected);
    assert_eq!(
        facts.problems,
        [
            "state.json: its run is lab-a-002, not lab-a-001",
            "boot/: no boot's directory"
        ]
    );
    let md = markdown(&facts);
    for line in [
        "| `hv-release` | hv | `release` | up | failed | 0001 | root-checks: eth0 (<mac>) got no address |",
        "| `crash-replay` | hv | `test-crash` | panic-then-replay | launched | 0002 | - |",
        "| `hv-debug` | hv | `debug` | up | not run | - | - |",
    ] {
        assert!(md.contains(line), "{line}\n\nnot in:\n{md}");
    }
    let json = serde_json::to_value(&facts).unwrap();
    assert_eq!(json["steps"][1]["variant"], "release");
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn needs_a_plan_of_its_format_but_not_a_state() {
    let other = PLAN.replace("format = 1", "format = 2");
    let dir = bundle("plan", &[("plan.toml", &other), ("state.json", "{")]);
    let error = Bundle::load(&dir).err().unwrap();
    assert!(format!("{error:#}").contains("format is 2"), "{error:#}");
    fs::write(dir.join("plan.toml"), PLAN).unwrap();
    let bundle = Bundle::load(&dir).unwrap();
    assert!(bundle.state.is_none());
    assert!(bundle.problems[0].starts_with("state.json: "));
    fs::remove_file(dir.join("plan.toml")).unwrap();
    assert!(Bundle::load(&dir).is_err());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn refuses_a_run_that_names_no_file_of_its_own() {
    for run in [
        "../../outside",
        "/out",
        "",
        "-a",
        "Lab",
        "nul",
        "com1",
        "lpt0",
        &"a".repeat(33),
    ] {
        let plan = PLAN.replace("lab-a-001", run);
        let dir = bundle("run", &[("plan.toml", &plan)]);
        let error = Bundle::load(&dir).err().unwrap();
        assert!(format!("{error:#}").contains("name"), "{run}: {error:#}");
        fs::remove_dir_all(&dir).unwrap();
    }
}

#[test]
fn scrubs_every_string_that_it_writes() {
    let mac = "02-00-00-aa-bb-cc";
    let plan = PLAN
        .replace("lab-a-001", mac)
        .replace("\"debug\"", "\"02-00-00-aa-bb-dd\"");
    let dir = bundle("scrub", &[("plan.toml", &plan)]);
    let out = dir.join("report");
    write(&Bundle::load(&dir).unwrap(), &out).unwrap();
    for file in ["report.md", "facts.json"] {
        let text = fs::read_to_string(out.join(file)).unwrap();
        assert!(
            text.contains("<mac>") && !text.contains("02-00-00"),
            "{file}:\n{text}"
        );
    }
    // Each file was renamed into place, with no temporary file left behind.
    let mut files: Vec<String> = (fs::read_dir(&out).unwrap())
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();
    files.sort();
    assert_eq!(files, ["facts.json", "report.md"]);
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn keeps_the_rows_of_names_like_labels() {
    for variant in ["serialnumber", "iserial"] {
        let plan = PLAN.replace("\"debug\"", &format!("\"{variant}\""));
        let summary = (REFUSED.replace("\"release\"", &format!("\"{variant}\"")))
            .replace("test-crash", variant);
        let dir = bundle(
            "label",
            &[("plan.toml", &plan), ("boot/0001/boot.json", &summary)],
        );
        let out = dir.join("report");
        write(&Bundle::load(&dir).unwrap(), &out).unwrap();
        let md = fs::read_to_string(out.join("report.md")).unwrap();
        let rows = [
            format!("| `hv-debug` | hv | `{variant}` | up | not run | - | - |"),
            format!(
                "| 0001 | `hv-release` | hv | `{variant}` | `0123456789ab` `{variant}` +`{variant}` \
                 (dirty) | hv-stopped (from the next boot) | - | - | hv refuses to start: the firmware \
                 lists no DMAR |"
            ),
        ];
        for row in rows {
            assert!(md.contains(&row), "{row}\n\nnot in:\n{md}");
        }
        fs::remove_dir_all(&dir).unwrap();
    }
}

/// A boot of hv that refused to start, as the next boot's runner recorded it: its `reason` is hv's
/// line without the record's `hv: error: `.
const REFUSED: &str = r#"{ "format": 1, "run": "lab-a-001", "seq": 1, "step": "hv-release",
  "attempt": 0, "stage": "hv", "variant": "release", "image": null,
  "hv": { "commit": "0123456789abcdef0123456789abcdef01234567", "dirty": true,
          "profile": "release", "features": ["test-crash"] },
  "start": null, "end": null, "outcome": "hv-stopped",
  "reason": "hv refuses to start: the firmware lists no DMAR", "written_by": "next-boot" }"#;

#[test]
fn reports_each_boot_and_its_tests() {
    let state = STATE.replace("lab-a-002", "lab-a-001");
    let probe = r#"{ "format": 1, "test": "probe", "result": "passed", "reason": null }"#;
    let checks = r#"{ "format": 1, "test": "root-checks", "result": "failed",
        "reason": "eth0 (02:00:00:aa:bb:cc) got no address" }"#;
    let dir = bundle(
        "boots",
        &[
            ("plan.toml", PLAN),
            ("state.json", &state),
            ("boot/0000/tests/probe.json", probe),
            ("boot/0001/boot.json", REFUSED),
            ("boot/0002/boot.json", r#"{ "format": 2 }"#),
            ("boot/0002/tests/root-checks.json", checks),
            ("boot/notes/todo.txt", ""),
        ],
    );
    let bundle = Bundle::load(&dir).unwrap();
    let facts = facts(&bundle);
    let seqs: Vec<_> = facts.boots.iter().map(|boot| boot.seq).collect();
    assert_eq!(seqs, [0, 1, 2]);
    assert!(facts.boots[2].summary.is_none());
    let reason = facts.boots[2].tests[0].reason.as_deref();
    assert_eq!(reason, Some("eth0 (<mac>) got no address"));
    assert_eq!(facts.problems.len(), 3, "{:?}", facts.problems);
    assert!(facts.problems[0].starts_with("boot/0000/boot.json: "));
    assert_eq!(
        facts.problems[1],
        "boot/0002/boot.json: its format is 2, not 1"
    );
    assert_eq!(facts.problems[2], "boot/notes: not a boot's directory");
    let md = markdown(&facts);
    for line in [
        "| 0001 | `hv-release` | hv | `release` | `0123456789ab` `release` +`test-crash` (dirty) | hv-stopped (from the next boot) | - | - | hv refuses to start: the firmware lists no DMAR |",
        "| 0002 | - | - | - | - | no boot.json | - | - | - |",
        "- Boot 0002, `root-checks`: failed: eth0 (<mac>) got no address",
    ] {
        assert!(md.contains(line), "{line}\n\nnot in:\n{md}");
    }
    let json = serde_json::to_value(&facts).unwrap();
    assert_eq!(json["boots"][1]["outcome"], "hv-stopped");
    assert_eq!(json["boots"][1]["hv"]["features"][0], "test-crash");
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn lists_a_test_that_ran_again_apart_from_failures() {
    let state = STATE.replace("lab-a-002", "lab-a-001");
    let again = r#"{ "format": 1, "test": "root-checks", "result": "again", "reason": null }"#;
    let passed = r#"{ "format": 1, "test": "root-checks", "result": "passed", "reason": null }"#;
    let dir = bundle(
        "again",
        &[
            ("plan.toml", PLAN),
            ("state.json", &state),
            ("boot/0001/tests/root-checks.json", again),
            (
                "boot/0001/tests/root-checks.log",
                "children up; rebooting to check the reset\n",
            ),
            ("boot/0002/tests/root-checks.json", passed),
        ],
    );
    let bundle = Bundle::load(&dir).unwrap();
    let facts = facts(&bundle);
    assert_eq!(facts.boots[0].tests[0].result, "again");
    let md = markdown(&facts);
    let failures = md.split("## Tests that didn't pass").nth(1).unwrap();
    assert!(failures.trim_start().starts_with("None."), "{md}");
    assert!(
        md.contains("## Tests that ran again after a reboot\n\n- Boot 0001, `root-checks`: rebooted to run again"),
        "{md}"
    );
    assert!(!md.contains("`root-checks`'s output"), "{md}");
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn flags_what_isnt_its_boots_own() {
    let mac = "02:00:00:aa:bb:cc";
    let state = STATE.replace("lab-a-002", "lab-a-001");
    let other_run = REFUSED.replace("lab-a-001", "lab-a-000");
    let leaky = REFUSED.replace("0123456789abcdef0123456789abcdef01234567", mac);
    let dir = bundle(
        "own",
        &[
            ("plan.toml", PLAN),
            ("state.json", &state),
            ("boot/0001/boot.json", &other_run),
            ("boot/0002/boot.json", &leaky),
            ("boot/0003", ""),
            (
                "boot/0004/boot.json",
                &REFUSED.replace("\"seq\": 1", "\"seq\": 4"),
            ),
            ("boot/0004/tests", ""),
        ],
    );
    let bundle = Bundle::load(&dir).unwrap();
    let facts = facts(&bundle);
    let seqs: Vec<_> = facts.boots.iter().map(|boot| boot.seq).collect();
    assert_eq!(seqs, [1, 2, 4]);
    let problems = &facts.problems;
    assert_eq!(problems.len(), 4, "{problems:?}");
    assert_eq!(
        problems[0],
        "boot/0001/boot.json: its run is lab-a-000, not lab-a-001"
    );
    assert_eq!(problems[1], "boot/0002/boot.json: its seq is 1, not 2");
    assert_eq!(problems[2], "boot/0003: not a boot's directory");
    assert!(
        problems[3].starts_with("boot/0004/tests/: "),
        "{problems:?}"
    );
    let out = dir.join("report");
    write(&bundle, &out).unwrap();
    let md = fs::read_to_string(out.join("report.md")).unwrap();
    assert!(!md.contains("02:00:00:aa"), "{md}");
    fs::remove_dir_all(&dir).unwrap();
}

/// A copy of hv's persistent log region, as hvloader writes it, whose boot `boot` wrote `log`.
fn region(boot: u64, log: &[u8]) -> Vec<u8> {
    let mut bytes = vec![0; SIZE];
    let check = !(MAGIC ^ boot ^ ((u64::from(VERSION) << 32) | u64::from(PAGES)));
    for (at, value) in [(0, MAGIC), (16, boot), (24, check)] {
        bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
    }
    bytes[8..12].copy_from_slice(&VERSION.to_le_bytes());
    bytes[12..16].copy_from_slice(&PAGES.to_le_bytes());
    bytes[HEADER..HEADER + log.len()].copy_from_slice(log);
    let written = u64::try_from(log.len()).unwrap();
    bytes[HEADER + CAPACITY..].copy_from_slice(&written.to_le_bytes());
    bytes
}

#[test]
fn decodes_each_boots_copy_of_the_log() {
    let state = STATE.replace("lab-a-002", "lab-a-001");
    let dir = bundle("prevlog", &[("plan.toml", PLAN), ("state.json", &state)]);
    let log =
        b"hv: version\x07 0.1.0\nhv: eth0 02:00:00:aa:bb:cc\xff\nhv: SerialNumber\tSNX987654\n\
                hv: error: hv refuses to start: \x1b\n";
    let mut cut = region(3, log);
    cut.pop();
    let mut bad = region(4, log);
    bad[24] ^= 1;
    // A ring that wrapped, whose oldest line lost its start, `hv: SerialNumber `, to newer lines.
    let mut stream = b"SNX987654\n".to_vec();
    while stream.len() + 16 <= CAPACITY {
        stream.extend_from_slice(b"hv: filler\n");
    }
    stream.extend_from_slice(b"hv: ");
    stream.resize(CAPACITY - 1, b'z');
    stream.push(b'\n');
    let mut wrapped = region(5, &stream);
    let twice = u64::try_from(2 * CAPACITY).unwrap();
    wrapped[HEADER + CAPACITY..].copy_from_slice(&twice.to_le_bytes());
    let copies = [
        ("0001", region(3, log)),
        ("0002", cut),
        ("0003", bad),
        ("0004", wrapped),
    ];
    for (seq, bytes) in copies {
        fs::create_dir_all(dir.join(format!("boot/{seq}"))).unwrap();
        fs::write(dir.join(format!("boot/{seq}/prevlog.bin")), bytes).unwrap();
    }
    let bundle = Bundle::load(&dir).unwrap();
    let copy = bundle.boots[0].prevlog.as_ref().unwrap();
    let written = u64::try_from(log.len()).unwrap();
    assert_eq!((copy.boot, copy.written), (3, written));
    assert!(bundle.boots[1].prevlog.is_none() && bundle.boots[2].prevlog.is_none());
    let bad: Vec<_> = (bundle.problems.iter())
        .filter(|problem| problem.contains("prevlog.bin"))
        .collect();
    assert_eq!(bad.len(), 2, "{:?}", bundle.problems);
    assert!(
        bad[0].starts_with("boot/0002/prevlog.bin: not a "),
        "{bad:?}"
    );
    let out = dir.join("report");
    // What a report written there before left, from copies that this bundle doesn't have, and
    // files that only look like it, which stay.
    let kept = ["notes/prevlog.txt", "0009/notes.md"];
    for old in ["0002/prevlog.txt", "0009/prevlog.txt"].iter().chain(&kept) {
        let old = out.join("boot").join(old);
        fs::create_dir_all(old.parent().unwrap()).unwrap();
        fs::write(old, "hv: old\n").unwrap();
    }
    // A link to a boot's directory elsewhere, whose copy isn't the report's to remove.
    #[cfg(unix)]
    {
        fs::create_dir_all(dir.join("elsewhere")).unwrap();
        fs::write(dir.join("elsewhere/prevlog.txt"), "hv: old\n").unwrap();
        std::os::unix::fs::symlink(dir.join("elsewhere"), out.join("boot/0008")).unwrap();
    }
    write(&bundle, &out).unwrap();
    let text = fs::read_to_string(out.join("boot/0001/prevlog.txt")).unwrap();
    let shown = "hv: version? 0.1.0\nhv: eth0 <mac>?\nhv: SerialNumber?<serial>\n\
                 hv: error: hv refuses to start: ?\n";
    assert_eq!(text, shown);
    assert!(!out.join("boot/0002").exists());
    assert!(!out.join("boot/0009/prevlog.txt").exists());
    assert!(kept.iter().all(|kept| out.join("boot").join(kept).exists()));
    #[cfg(unix)]
    assert!(dir.join("elsewhere/prevlog.txt").exists());
    let text = fs::read_to_string(out.join("boot/0004/prevlog.txt")).unwrap();
    let mark = format!("[report: hv overwrote the first {CAPACITY} bytes of its log]");
    let first: Vec<_> = text.lines().take(2).collect();
    assert_eq!(first, [&*mark, "hv: filler"]);
    assert!(!text.contains("SNX"));
    let md = fs::read_to_string(out.join("report.md")).unwrap();
    let line = format!(
        "- Boot 0001 found the log of the region's boot 3, of {written} bytes: `boot/0001/prevlog.txt`"
    );
    assert!(md.contains(&line), "{line}\n\nnot in:\n{md}");
    fs::remove_dir_all(&dir).unwrap();
}

/// A boot's `boot.json`, in the plan's run.
fn summary(seq: u32, stage: &str, fresh: bool) -> String {
    format!(
        r#"{{ "format": 1, "run": "lab-a-001", "seq": {seq}, "step": null, "stage": "{stage}",
            "variant": null, "hv": null, "start": null, "end": null, "outcome": "unknown",
            "reason": null, "fresh": {fresh}, "written_by": "this-boot" }}"#
    )
}

#[test]
fn finds_each_boot_of_hvs_log() {
    let state = STATE.replace("lab-a-002", "lab-a-001");
    let refusal = "hv refuses to start: the firmware lists no DMAR";
    let panic = "panic at hv/src/main.rs:1:2: test-crash";
    // A copy whose last record a reset cut short.
    let older = region(1, b"hv: older\nhv: cut sh");
    let refused = region(2, format!("hv: error: {refusal}\n").as_bytes());
    let fatal = format!("hv: error: fatal error; hv stops\nhv: error: {panic}\n");
    let panicked = region(0, fatal.as_bytes());
    let boots = [
        ("native", false, None),
        ("hv", false, Some(&older)),
        ("hv", false, Some(&refused)),
        // Boot 2 stopped before it took the region over, so boot 3 found what boot 2 found.
        ("hv", true, Some(&refused)),
        // Boot 4 started the region over, and wrote just what it found.
        ("hv", true, Some(&panicked)),
        ("hv", false, Some(&panicked)),
    ];
    let dir = bundle("logs", &[("plan.toml", PLAN), ("state.json", &state)]);
    for (seq, (stage, fresh, copy)) in (0..).zip(boots) {
        let boot = dir.join(format!("boot/{seq:04}"));
        fs::create_dir_all(&boot).unwrap();
        fs::write(boot.join("boot.json"), summary(seq, stage, fresh)).unwrap();
        if let Some(copy) = copy {
            fs::write(boot.join("prevlog.bin"), copy).unwrap();
        }
    }
    // What the runner followed until a reset cut it in the middle of a record.
    let followed = "hv: bootstrap processor: CPU 0, x2APIC ID 8\nhv: the root runs\n\
                    hv: NMI kick round trip on CPU 1, x2APIC ID 2";
    fs::write(dir.join("boot/0005/hv.log"), followed).unwrap();
    // Boot 0's probe predicts boot 1's refusal, which every boot of hv after it should repeat.
    let predict = format!(
        r#"{{ "format": 1, "checks": [
            {{ "id": "bootinfo", "verdict": "unknown", "stops": true, "message": null, "detail": null }},
            {{ "id": "dmar-present", "verdict": "refuse", "stops": true, "message": "{refusal}",
              "detail": null }} ],
          "children_on_every_cpu": null, "cpus_without_children": [] }}"#
    );
    fs::create_dir_all(dir.join("boot/0000/probe")).unwrap();
    fs::write(dir.join("boot/0000/probe/predict.json"), predict).unwrap();
    let bundle = Bundle::load(&dir).unwrap();
    let copy = bundle.boots[1].prevlog.as_ref().unwrap();
    assert_eq!(copy.text, "hv: older\nhv: cut sh");
    let out = dir.join("report");
    write(&bundle, &out).unwrap();
    let shown = fs::read_to_string(out.join("boot/0001/prevlog.txt")).unwrap();
    let cut = "hv: cut sh\n[report: the copy ends in the middle of the record above]\n";
    assert!(shown.ends_with(cut), "{shown}");
    let facts = facts(&bundle);
    let logs: Vec<_> = (facts.logs.iter())
        .map(|log| {
            let stop = log.log.as_ref().and_then(|log| log.stop.as_deref());
            (log.seq, log.source, stop)
        })
        .collect();
    let expected = [
        (1, Some(Source::NextCopy), Some(refusal)),
        (2, Some(Source::Untouched), None),
        (3, Some(Source::NextCopy), Some(panic)),
        (4, Some(Source::NextCopy), Some(panic)),
        (5, Some(Source::Followed), None),
    ];
    assert_eq!(logs, expected);
    // The cut record names x2APIC ID 2, which may have been 20: it's left out.
    let cpus = &facts.logs[4].log.as_ref().unwrap().cpus;
    assert_eq!(cpus.iter().collect::<Vec<_>>(), [(&0, &8)]);
    // Boot 1 refused as boot 0's probe predicted; every later boot of hv didn't.
    let mismatches: Vec<_> = (facts.logs.iter())
        .map(|log| {
            log.predictions
                .as_ref()
                .map(|found| (found.probe, found.mismatches.len()))
        })
        .collect();
    assert_eq!(
        mismatches,
        [
            Some((0, 0)),
            Some((0, 1)),
            Some((0, 1)),
            Some((0, 1)),
            Some((0, 1))
        ]
    );
    let found = facts.logs[4].predictions.as_ref().unwrap();
    assert!(
        found.mismatches[0].ends_with("but hv didn't stop"),
        "{:?}",
        found.mismatches
    );
    assert_eq!(found.unknown, ["bootinfo"]);
    let md = markdown(&facts);
    let predicted = format!("`dmar-present`: the probe predicts that hv stops on `{refusal}`");
    for line in [
        "- Mismatches with the probe's predictions: 4".to_owned(),
        format!(
            "- Boot 0001 stopped (boot 0002's copy): {refusal}\n  - As boot 0000's probe predicts."
        ),
        "- Boot 0002: hv stopped before it took the persistent log region over".to_owned(),
        format!(
            "  - Mismatch with boot 0000's probe: {predicted}, but hv stopped before its persistent log started"
        ),
        format!("- Boot 0004 stopped (boot 0005's copy): {panic}"),
        "- Boot 0005: no stop, and 0 errors (hv.log)".to_owned(),
        format!("  - Mismatch with boot 0000's probe: {predicted}, but hv didn't stop"),
        "  - The probe couldn't tell whether every CPU runs children.".to_owned(),
    ] {
        assert!(md.contains(&line), "{line}\n\nnot in:\n{md}");
    }
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn compares_each_boot_with_the_last_probe_only() {
    let state = STATE.replace("lab-a-002", "lab-a-001");
    let predict = r#"{ "format": 1, "checks": [], "children_on_every_cpu": null,
        "cpus_without_children": [] }"#;
    let files = [
        ("plan.toml", PLAN),
        ("state.json", &state),
        ("boot/0000/probe/predict.json", predict),
        // Boot 1's probe ran, but left no predictions, so boot 2's can't be compared.
        ("boot/0001/probe/cpus.txt", "CPU 0\n"),
    ];
    let dir = bundle("probes", &files);
    for (seq, stage) in (0..).zip(["native", "native", "hv", "native"]) {
        let boot = dir.join(format!("boot/{seq:04}"));
        fs::create_dir_all(&boot).unwrap();
        fs::write(boot.join("boot.json"), summary(seq, stage, false)).unwrap();
    }
    let copy = region(1, b"hv: the root runs\n");
    fs::write(dir.join("boot/0003/prevlog.bin"), copy).unwrap();
    let bundle = Bundle::load(&dir).unwrap();
    assert!(bundle.boots[0].predictions.is_some() && bundle.boots[1].probe);
    let missing = "boot/0001/probe/predict.json: ";
    assert!(bundle.problems.iter().any(|p| p.starts_with(missing)));
    let facts = facts(&bundle);
    assert_eq!(facts.logs[0].source, Some(Source::NextCopy));
    assert!(facts.logs[0].predictions.is_none());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn shows_what_a_log_may_have_lost() {
    let mut md = String::new();
    let found = Comparison {
        unseen: vec!["survey-smt".into()],
        children_on_every_cpu: Some(true),
        ..Comparison::default()
    };
    comparison(&mut md, &found, "boot 0000's probe", "The probe", "  ");
    let line = "  - Unseen, as the log may lack the records that hold them: `survey-smt`\n";
    assert_eq!(md, line);
}

#[test]
fn lists_the_cpus_without_children() {
    let mut md = String::new();
    let found = Comparison {
        children_on_every_cpu: Some(false),
        cpus_without_children: vec![(6, Some(3)), (9, None)],
        ..Comparison::default()
    };
    comparison(&mut md, &found, "boot 0000's probe", "The probe", "  ");
    cpus(&mut md, &found);
    let cpus = "  - CPUs without children: x2APIC ID 6 (hv's CPU 3), x2APIC ID 9\n";
    assert_eq!(md, format!("  - As boot 0000's probe predicts.\n{cpus}"));
}

#[test]
fn shows_the_last_lines_of_each_failure() {
    let state = STATE.replace("lab-a-002", "lab-a-001");
    let checks = r#"{ "format": 1, "test": "root-checks", "result": "failed", "reason": null }"#;
    // A journal that a reset cut, so that its last line has no line break.
    let journal = (1..=40)
        .map(|n| format!("line {n}"))
        .collect::<Vec<_>>()
        .join("\n");
    // A test that a reset stopped before its result, whose output ends in blank lines.
    let stress: String = (1..=40).map(|n| format!("step {n}\n")).collect::<String>() + "\n\n";
    let files = [
        ("plan.toml", PLAN),
        ("state.json", &state),
        ("boot/0001/journal.txt", &journal),
        ("boot/0001/tests/root-checks.json", checks),
        ("boot/0001/tests/root-checks.log", "eth0: no carrier\n```\n"),
        ("boot/0001/tests/stress.log", &stress),
    ];
    let dir = bundle("failures", &files);
    // Boot 0001's summary didn't survive, so its step's stage stands in, for its log's too.
    let boot = dir.join("boot/0002");
    fs::create_dir_all(&boot).unwrap();
    fs::write(boot.join("boot.json"), summary(2, "hv", false)).unwrap();
    let log = b"hv: the root runs\nhv: error: CPU 3 (x2APIC ID 6) didn't come online\n\
                hv: error: fatal error; hv stops\nhv: error: panic at hv/src/main.rs:1:2: oops\n";
    fs::write(dir.join("boot/0002/prevlog.bin"), region(1, log)).unwrap();
    let md = markdown(&facts(&Bundle::load(&dir).unwrap()));
    for part in [
        "### `hv-release`: failed, boot 0001\n",
        "hv's log, from boot 0002's copy, its last lines:\n\n```text\nhv: the root runs\n",
        "\nhv's stop names no check that the predictions know, so the report shows none of the \
         probe's records for it.\n",
        "The journal, its last lines:\n\n```text\nline 11\n",
        "line 40\n```\n",
        "`root-checks`'s output, its last lines:\n\n````text\neth0: no carrier\n```\n````\n",
        "- Boot 0001, `stress`: no result\n",
        "`stress`'s output, its last lines:\n\n```text\nstep 13\n",
        "step 40\n\n\n```\n",
    ] {
        assert!(md.contains(part), "{part}\n\nnot in:\n{md}");
    }
    assert!(!md.contains("line 10\n") && !md.contains("step 12\n"));
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn shows_the_watchdog_of_a_boot_that_hung() {
    let state = STATE.replace("lab-a-002", "lab-a-001").replace(
        r#""result": "passed", "boots": [0], "reason": null"#,
        r#""result": "hung", "boots": [0], "reason": "the platform's watchdog reset the machine""#,
    );
    let hung = (summary(0, "native", false))
        .replace(r#""outcome": "unknown""#, r#""outcome": "hung""#)
        .replace("this-boot", "next-boot");
    let files = [
        ("plan.toml", PLAN),
        ("state.json", &state),
        ("boot/0000/boot.json", &hung),
    ];
    let dir = bundle("watchdog", &files);
    // Boot 0000's hvloader armed the TCO, and boot 0001's found that it ran out a second time.
    let (armed, found) = (
        tco_record(0, 0, 0, 0),
        tco_record(tco::SECOND_TO_STS, 0, 0, 0),
    );
    fs::write(dir.join("boot/0000/bootinfo.bin"), armed).unwrap();
    fs::create_dir_all(dir.join("boot/0001")).unwrap();
    fs::write(dir.join("boot/0001/bootinfo.bin"), found).unwrap();
    let md = markdown(&facts(&Bundle::load(&dir).unwrap()));
    for part in [
        "### `probe`: hung, boot 0000\n",
        "\nThe platform's watchdog, from hvloader's records:\n\n- boot 0000's hvloader armed the TCO \
         (section 12): TCO1_CNT 0x0000, the timer running;",
        "- boot 0001's hvloader found the TCO (section 11): TCO2_STS 0x0002, SECOND_TO_STS set",
        "- so the platform's watchdog reset the machine, as the runner reads these records\n",
    ] {
        assert!(md.contains(part), "{part}\n\nnot in:\n{md}");
    }
    // A boot whose directory is missing, though a later boot's isn't, has no record that tells.
    fs::rename(dir.join("boot/0001"), dir.join("boot/0002")).unwrap();
    let md = markdown(&facts(&Bundle::load(&dir).unwrap()));
    let missing = "- boot 0001 has no record that the report reads\n- so these records don't say";
    assert!(md.contains(missing), "{missing}\n\nnot in:\n{md}");
    // Without any later directory, boot 0000's summary, which the next boot wrote, shows it ran.
    fs::remove_dir_all(dir.join("boot/0002")).unwrap();
    let md = markdown(&facts(&Bundle::load(&dir).unwrap()));
    assert!(md.contains(missing), "{missing}\n\nnot in:\n{md}");
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn reports_a_run_that_ended_on_its_plan() {
    let state = STATE.replace("lab-a-002", "unnamed");
    let ended = state.replace(r#""end": null"#, r#""end": "bad-plan""#);
    let boot = summary(0, "native", false).replace("lab-a-001", "unnamed");
    let plan = "format = 1\nrun = \"lab-a-001\"\nbudget_minutes =\n";
    let files = [
        ("plan.toml", plan),
        ("state.json", &state),
        ("boot/0000/boot.json", &boot),
        ("boot/0000/state.json.bad", "{"),
    ];
    let dir = bundle("bad-plan", &files);
    // A plan that doesn't parse still stops the report, unless the run ended on it.
    let error = Bundle::load(&dir).err().unwrap();
    assert!(format!("{error:#}").starts_with("plan.toml: "), "{error:#}");
    fs::write(dir.join("state.json"), ended).unwrap();
    let bundle = Bundle::load(&dir).unwrap();
    assert!(bundle.plan.is_none() && bundle.problems.is_empty());
    let facts = facts(&bundle);
    let md = markdown(&facts);
    for part in [
        "# Bare-metal run `unnamed`\n\n- End: bad-plan\n- Boots: 1\n\
         - The state didn't parse: boot 0000 keeps it as `state.json.bad`\n",
        "The runner refused the plan, so the run has no steps:\n\n```text\nplan.toml: ",
    ] {
        assert!(md.contains(part), "{part}\n\nnot in:\n{md}");
    }
    let json = serde_json::to_value(&facts).unwrap();
    assert!(json["plan_error"].is_string() && json["max_boots"].is_null());
    assert_eq!(json["boots"][0]["bad_state"], true);
    // The report reads a plan as the runner does: bytes that aren't UTF-8, and a stage that only
    // the runner's parser refuses, end a run too, and say why.
    let plan_error = |plan: &[u8]| {
        fs::write(dir.join("plan.toml"), plan).unwrap();
        Bundle::load(&dir).unwrap().plan_error.unwrap()
    };
    assert!(plan_error(b"format = 1\xff\n").contains("utf-8"));
    let cold = PLAN.replace(r#"stage = "native""#, r#"stage = "cold""#);
    assert!(plan_error(cold.as_bytes()).contains("cold"));
    // A plan that parses here, though the run ended on it, has the runner's own reason.
    let recorded = summary(1, "native", false)
        .replace("lab-a-001", "unnamed")
        .replace(
            r#""reason": null"#,
            r#""reason": "plan.toml: unknown field `rerun`""#,
        );
    fs::create_dir_all(dir.join("boot/0001")).unwrap();
    fs::write(dir.join("boot/0001/boot.json"), recorded).unwrap();
    assert_eq!(
        plan_error(PLAN.as_bytes()),
        "plan.toml: unknown field `rerun`\n"
    );
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn shows_each_attempt_of_a_failed_step() {
    // hv-release failed on boot 0001, and again on its retry's boot 0002, the only one that the
    // state keeps.
    let state =
        (STATE.replace("lab-a-002", "lab-a-001")).replace(r#""boots": [1]"#, r#""boots": [2]"#);
    let files = [
        ("plan.toml", PLAN),
        ("state.json", &state),
        ("boot/0001/journal.txt", "attempt 0\n"),
        ("boot/0002/journal.txt", "attempt 1\n"),
    ];
    let dir = bundle("retries", &files);
    let named = summary(1, "hv", false).replace(r#""step": null"#, r#""step": "hv-release""#);
    fs::write(dir.join("boot/0001/boot.json"), named).unwrap();
    let md = markdown(&facts(&Bundle::load(&dir).unwrap()));
    let first = md.find("### `hv-release`: failed, boot 0001\n");
    let second = md.find("### `hv-release`: failed, boot 0002\n");
    assert!(first.is_some() && first < second, "{md}");
    for part in ["```text\nattempt 0\n```", "```text\nattempt 1\n```"] {
        assert!(md.contains(part), "{part}\n\nnot in:\n{md}");
    }
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn decides_with_the_replay_of_each_boots_record() {
    // As in a QEMU rehearsal: boot 0's probe leaves q35's host bridge to the replay, which refuses
    // it over boot 0's record, and boot 1's hv refuses it too, as boot 2's copy shows.
    let state = STATE.replace("lab-a-002", "lab-a-001");
    let predict = r#"{ "format": 1, "checks": [
        { "id": "x2apic", "verdict": "pass", "stops": true, "message": null, "detail": null },
        { "id": "bootinfo", "verdict": "unknown", "stops": true, "message": null,
          "detail": "the replay decides" },
        { "id": "locks-host-bridge", "verdict": "unknown", "stops": true, "message": null,
          "detail": "the replay decides" } ],
        "children_on_every_cpu": true, "cpus_without_children": [] }"#;
    let files = [
        ("plan.toml", PLAN),
        ("state.json", &state),
        ("boot/0000/probe/predict.json", predict),
        ("boot/0000/probe/hostbridge.json", HOST_BRIDGE),
    ];
    let dir = bundle("replay", &files);
    for (seq, stage) in (0..).zip(["native", "hv", "native"]) {
        let boot = dir.join(format!("boot/{seq:04}"));
        fs::create_dir_all(&boot).unwrap();
        fs::write(boot.join("boot.json"), summary(seq, stage, false)).unwrap();
    }
    // The replay crate's records: boot 0's native one, and boot 1's own, of a boot of hv whose
    // hv.toml lets it run past the bridge, so that hv's stop there contradicts its own record.
    let native = include_bytes!("../../../../crates/hv-bm-replay/tests/records/native-boot0.bin");
    let own = include_bytes!("../../../../crates/hv-bm-replay/tests/records/oneshot-boot0.bin");
    fs::write(dir.join("boot/0000/bootinfo.bin"), native).unwrap();
    fs::write(dir.join("boot/0001/bootinfo.bin"), own).unwrap();
    fs::write(dir.join("boot/0002/bootinfo.bin"), "not a record").unwrap();
    let bridge = "hv refuses to start: hv doesn't know the lock bits of host bridge 8086:29c0";
    let log = format!("hv: error: fatal error; hv stops\nhv: error: {bridge}\n");
    fs::write(dir.join("boot/0002/prevlog.bin"), region(1, log.as_bytes())).unwrap();
    let bundle = Bundle::load(&dir).unwrap();
    let bad = "boot/0002/bootinfo.bin: not a record";
    assert!(
        bundle.problems.iter().any(|p| p.starts_with(bad)),
        "{:?}",
        bundle.problems
    );
    let md = markdown(&facts(&bundle));
    for line in [
        "- Mismatches with the probe's predictions: 0\n\
         - Mismatches with the replay of each boot's record: 0\n"
            .to_owned(),
        format!(
            "- Boot 0001 stopped (boot 0002's copy): {bridge}\n  - As boot 0000's probe predicts.\n\
             \x20 - The probe couldn't decide: `bootinfo`\n"
        ),
        format!(
            "  - Against the replay of its own record:\n    - No check predicts: {bridge}\n\
             \x20   - The replay couldn't decide: `vtd-domain-pool`, `mitigations`\n"
        ),
        // The check that the replay of boot 0's record predicts, which hv stopped on, reads the
        // host bridge's record.
        "\nThe check that stopped hv, `locks-host-bridge`, reads these records of boot 0000's \
         probe:\n\n`hostbridge.json`:\n\n```text\n\"config\": {\"0x0\":\"0x29c08086\"}\n\
         \"device\": \"29c0\"\n\"known\": false\n\"vendor\": \"8086\"\n```\n"
            .to_owned(),
    ] {
        assert!(md.contains(&line), "{line}\n\nnot in:\n{md}");
    }
    fs::remove_dir_all(&dir).unwrap();
}

/// The host bridge's record of QEMU's q35, which hv's lock table doesn't know, as the probe
/// writes it.
const HOST_BRIDGE: &str = r#"{ "format": 1, "vendor": "8086", "device": "29c0", "known": false,
    "config": { "0x0": "0x29c08086" } }"#;

#[test]
fn shows_the_records_that_the_check_that_stopped_hv_reads() {
    // Boot 0's probe predicts the DMAR's refusal, which boot 1's hv stops on, as boot 2's copy of
    // the region shows. Boot 2's probe, which found no DMAR, came too late to explain that stop.
    let state = STATE.replace("lab-a-002", "lab-a-001");
    let units = "hv refuses to start: the DMAR's units: NoCatchAll";
    let predict = format!(
        r#"{{ "format": 1, "checks": [ {{ "id": "dmar-units", "verdict": "refuse", "stops": true,
              "message": "{units}", "detail": null }} ],
            "children_on_every_cpu": true, "cpus_without_children": [] }}"#
    );
    let dmar = r#"{ "format": 1, "present": true, "error": null, "units": [], "rmrrs": [] }"#;
    let later = dmar.replace("true", "false");
    let files = [
        ("plan.toml", PLAN),
        ("state.json", &state),
        ("boot/0000/probe/predict.json", &predict),
        ("boot/0000/probe/dmar.json", dmar),
        ("boot/0002/probe/dmar.json", &later),
    ];
    let dir = bundle("stop-facts", &files);
    for (seq, stage) in (0..).zip(["native", "hv", "native"]) {
        let boot = dir.join(format!("boot/{seq:04}"));
        fs::create_dir_all(&boot).unwrap();
        fs::write(boot.join("boot.json"), summary(seq, stage, false)).unwrap();
    }
    let stop = |line: &str| {
        let log = format!("hv: error: fatal error; hv stops\nhv: error: {line}\n");
        fs::write(dir.join("boot/0002/prevlog.bin"), region(1, log.as_bytes())).unwrap();
        markdown(&facts(&Bundle::load(&dir).unwrap()))
    };
    let md = stop(units);
    let shown = "\nThe check that stopped hv, `dmar-units`, reads these records of boot 0000's probe:\
                 \n\n`dmar.json`:\n\n```text\n\"error\": null\n\"present\": true\n\"rmrrs\": []\n\
                 \"units\": []\n```\n";
    assert!(md.contains(shown), "{shown}\n\nnot in:\n{md}");
    // A stop that names no check that the predictions know gets a note, and no records.
    let md = stop("panic at hv/src/main.rs:1:2: oops");
    let note = "\nhv's stop names no check that the predictions know, so the report shows none of \
                the probe's records for it.\n";
    assert!(md.contains(note), "{note}\n\nnot in:\n{md}");
    assert!(!md.contains("`dmar.json`:"));
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn reads_no_more_of_a_file_than_it_needs() {
    let state = STATE.replace("lab-a-002", "lab-a-001");
    let dir = bundle("limits", &[("plan.toml", PLAN), ("state.json", &state)]);
    let boot = dir.join("boot/0000");
    fs::create_dir_all(&boot).unwrap();
    // A record padded past its limit, and a log that grew past its own, whose last lines read, after
    // a mark that tells the log's reading that records may be missing.
    let padded = summary(0, "hv", false) + &" ".repeat(4 << 20);
    fs::write(boot.join("boot.json"), padded).unwrap();
    fs::write(
        boot.join("hv.log"),
        "x".repeat(16 << 20) + "\nhv: the root runs\n",
    )
    .unwrap();
    // One whose last 16 MiB start right after a line break keeps that line.
    let aligned = "a".repeat(9) + "\nhv: kept whole\n" + &"z".repeat((16 << 20) - 16) + "\n";
    fs::create_dir_all(dir.join("boot/0001")).unwrap();
    fs::write(dir.join("boot/0001/hv.log"), aligned).unwrap();
    let bundle = Bundle::load(&dir).unwrap();
    let problems = &bundle.problems;
    let padded = "boot/0000/boot.json: more than 4194304 bytes".to_owned();
    assert!(problems.contains(&padded), "{problems:?}");
    let grown = "boot/0000/hv.log: more than 16777216 bytes, of which the report reads the last";
    assert!(problems.contains(&grown.to_owned()), "{problems:?}");
    let mark = "[report: the report reads only this log's last 16777216 bytes]\n";
    let followed = bundle.boots[0].followed.as_deref().unwrap();
    assert_eq!(followed, format!("{mark}hv: the root runs\n"));
    assert!(hvlog::parse(followed).lost);
    let followed = bundle.boots[1].followed.as_deref().unwrap();
    assert!(followed.starts_with(&format!("{mark}hv: kept whole\n")));
    // A plan past its limit stops the report.
    fs::write(
        dir.join("plan.toml"),
        PLAN.to_owned() + &"#".repeat(4 << 20),
    )
    .unwrap();
    let error = Bundle::load(&dir).err().unwrap();
    assert!(
        format!("{error:#}").contains("plan.toml: more than"),
        "{error:#}"
    );
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn shows_the_machine_from_the_last_probe() {
    let bridge = |device| {
        format!(r#"{{ "format": 1, "vendor": "0xabcd", "device": "{device}", "known": true }}"#)
    };
    let (first, last) = (bridge("0x1234"), bridge("0x5678"));
    let files = [
        ("plan.toml", PLAN),
        ("boot/0000/probe/hostbridge.json", &first),
        ("boot/0001/probe/hostbridge.json", &last),
        ("boot/0001/probe/cpu.json", "{"),
        ("boot/0001/probe/vmx.json", r#"{ "format": 2, "cpus": [] }"#),
    ];
    let dir = bundle("machine", &files);
    let bundle = Bundle::load(&dir).unwrap();
    // Only the last probe's records make the machine's record, so the bundle keeps no others.
    assert!(bundle.boots[0].records.is_empty());
    assert!(bundle.boots[1].records.contains_key("hostbridge.json"));
    for cut in [
        "boot/0001/probe/cpu.json: ",
        "boot/0001/probe/vmx.json: its format is 2, not 1",
    ] {
        assert!(
            bundle.problems.iter().any(|p| p.starts_with(cut)),
            "{cut}: {:?}",
            bundle.problems
        );
    }
    let md = markdown(&facts(&bundle));
    for part in [
        "## The machine\n\nFrom boot 0001's probe.\n",
        "| Host bridge | 0xabcd:0x5678, in hv's lock table |\n",
        "| CPU | not recorded |\n",
        "| IA32_FEATURE_CONTROL | not recorded |\n",
    ] {
        assert!(md.contains(part), "{part}\n\nnot in:\n{md}");
    }
    fs::remove_dir_all(&dir).unwrap();
}
