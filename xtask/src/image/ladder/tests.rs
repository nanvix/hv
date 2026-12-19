use std::collections::BTreeSet;

use hvloader_core::config::{self, Stage};

use super::{Build, NATIVE_ARGS, Plan, WATCHDOG_ARGS, record, variant_toml};

/// A plan of a native step and three of hv, with two variants.
const PLAN: &str = r#"format = 1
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
timeout_minutes = 15

[[step]]
name = "crash-replay"
stage = "hv"
variant = "test-crash"
expect = "panic-then-replay"
timeout_minutes = 10

[[step]]
name = "hv-release-again"
stage = "hv"
variant = "release"
timeout_minutes = 15
"#;

/// The cargo features of hv in these tests.
fn features() -> BTreeSet<String> {
    ["test-crash", "test-hang"].map(str::to_owned).into()
}

/// The variants of the plan in `text`, each as its name, whether it's a release build, and its
/// features, for an image built with the release profile if `release`.
fn variants(text: &str, release: bool) -> Vec<(String, bool, Vec<String>)> {
    let plan = Plan::new(text.to_owned(), release, &features()).unwrap();
    (plan.variants.into_iter())
        .map(|variant| (variant.name, variant.release, variant.features))
        .collect()
}

#[test]
fn the_plan_names_the_variants_that_the_stick_builds() {
    let crash = || vec!["test-crash".to_owned()];
    assert_eq!(
        variants(PLAN, false),
        [
            ("release".to_owned(), true, vec![]),
            ("test-crash".to_owned(), false, crash())
        ]
    );
    // A feature's variant takes the image's profile, and debug and release their own.
    assert_eq!(
        variants(&PLAN.replace("\"release\"", "\"debug\""), true),
        [
            ("debug".to_owned(), false, vec![]),
            ("test-crash".to_owned(), true, crash())
        ]
    );
    let unknown = PLAN.replace("test-crash", "test-other");
    assert!(Plan::new(unknown, false, &features()).is_err());
    // The stick holds only a plan that the runner takes.
    let format = PLAN.replace("format = 1", "format = 2");
    assert!(Plan::new(format, false, &features()).is_err());
}

#[test]
fn the_sticks_hv_toml_has_the_ladder_and_the_native_boots_arguments() {
    let plan = Plan::new(PLAN.to_owned(), false, &features()).unwrap();
    let toml = plan.hv_toml("root=PARTUUID=0f1e ro").unwrap();
    let config = config::parse(&toml).unwrap();
    let ladder = config.ladder.unwrap();
    // hvloader allows twice the plan's boots.
    assert_eq!(
        (ladder.default, ladder.watchdog_seconds, ladder.max_boots),
        (Stage::Native, 600, 48)
    );
    assert_eq!(config.hv.image, r"\EFI\hv\hv.elf");
    let cmdline = format!("root=PARTUUID=0f1e ro {NATIVE_ARGS} {WATCHDOG_ARGS}");
    assert_eq!(config.root.cmdline, cmdline);
    assert!(!toml.contains("unsafe"), "{toml}");
    // Its limit stays within the boot directories' four digits.
    let long = PLAN.replace("max_boots = 24", "max_boots = 9000");
    let plan = Plan::new(long, false, &features()).unwrap();
    let config = config::parse(&plan.hv_toml("ro").unwrap()).unwrap();
    assert_eq!(config.ladder.unwrap().max_boots, 9999);
}

#[test]
fn a_variants_hv_toml_boots_its_own_hv_and_names_it() {
    let toml = variant_toml("root=PARTUUID=0f1e ro", "test-crash").unwrap();
    let config = config::parse(&toml).unwrap();
    assert_eq!(config.hv.image, r"\EFI\hv\v\test-crash\hv.elf");
    assert_eq!(config.hv.panic_seconds, 10);
    let debug = r#"[hv]
image = '\x'
log = "debug"
[root]
kernel = '\k'
"#;
    let debug = config::parse(debug);
    assert_eq!(config.hv.log_level, debug.unwrap().hv.log_level);
    assert_eq!(config.root.kernel, r"\EFI\hv\vmlinuz");
    let initrd = config.root.initrd.as_deref();
    assert_eq!(initrd, Some(r"\EFI\hv\initramfs.img"));
    let cmdline = "root=PARTUUID=0f1e ro systemd.watchdog_sec=120 hv.bm.stage=hv \
                   hv.bm.variant=test-crash";
    assert_eq!(config.root.cmdline, cmdline);
    // hvloader reads the ladder from the stick's own hv.toml only.
    assert_eq!(config.ladder, None);
    assert!(!toml.contains("unsafe"), "{toml}");
}

#[test]
fn records_name_the_build_as_the_runner_reads_it() {
    let image = Build {
        format: 1,
        commit: "0123abcd",
        dirty: true,
        profile: None,
        features: None,
    };
    let json = |build| serde_json::from_slice::<serde_json::Value>(&record(&build).unwrap());
    let expected = serde_json::json!({ "format": 1, "commit": "0123abcd", "dirty": true });
    assert_eq!(json(image).unwrap(), expected);
    let features = ["test-crash".to_owned()];
    let build = Build {
        profile: Some("dev"),
        features: Some(&features),
        ..image
    };
    let expected = serde_json::json!({
        "format": 1, "commit": "0123abcd", "dirty": true, "profile": "dev", "features": ["test-crash"]
    });
    assert_eq!(json(build).unwrap(), expected);
}
