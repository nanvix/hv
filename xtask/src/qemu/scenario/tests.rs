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
