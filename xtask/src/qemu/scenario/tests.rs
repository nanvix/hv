use super::Scenario;

#[test]
fn kernel_scenarios_boot_without_an_esp() {
    let kernel = "timeout-secs = 1\ndebug-exit = 0x20\n[kernel]\npackage = \"payloads\"\n";
    assert!(Scenario::parse(kernel).is_ok());
    for esp in [
        "[esp]\nboot = \"hvloader\"\n",
        "[esp.files]\n'EFI/hv/hv.toml' = \"hv.toml\"\n",
        "[esp.kernels]\n'EFI/hv/vmlinuz' = \"payloads\"\n",
    ] {
        let error = Scenario::parse(&format!("{kernel}{esp}")).err();
        let error = error.map(|error| error.to_string()).unwrap_or_default();
        assert!(error.contains("without an ESP"), "{esp:?}: {error:?}");
    }
}

#[test]
fn hv_features_are_feature_names_in_order() {
    let parse = |features: &str| {
        Scenario::parse(&format!(
            "timeout-secs = 1\ndebug-exit = 0x11\nhv-features = {features}\n"
        ))
    };
    let scenario = parse(r#"["test-ud", "test-pf", "test-ud"]"#).unwrap();
    assert_eq!(scenario.hv_features, ["test-pf", "test-ud"]);
    for features in [r#"[""]"#, r#"["test-ud,test-pf"]"#, r#"[" test-ud"]"#] {
        let Err(error) = parse(features) else {
            panic!("{features} parsed");
        };
        assert!(error.to_string().contains("isn't the name"), "{error}");
    }
}
