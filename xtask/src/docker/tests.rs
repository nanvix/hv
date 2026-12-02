use super::tag;

#[test]
fn the_tag_digests_the_dockerfile_and_the_build_arguments() {
    // printf 'FROM scratch\nA=1\nB=x@y\n' | sha256sum
    let args = ["A=1".to_owned(), "B=x@y".to_owned()];
    assert_eq!(tag(b"FROM scratch\n", &args), "hv-build:605f7fdf0fdc");
}
