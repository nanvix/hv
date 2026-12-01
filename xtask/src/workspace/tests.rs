use super::parse_packages;

#[test]
fn only_packages_with_an_hv_target_are_bare_metal() {
    let json = br#"{"packages": [
        {"name": "xtask", "metadata": null},
        {"name": "lib", "metadata": {"verus": {"verify": true}}},
        {"name": "hv", "metadata": {"hv": {"target": "x86_64-unknown-none"}}}
    ]}"#;
    let packages = parse_packages(json).unwrap();
    let targets: Vec<_> = packages.iter().map(|p| p.target.as_deref()).collect();
    assert_eq!(targets, [None, None, Some("x86_64-unknown-none")]);
}
