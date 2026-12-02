use super::scan;

const SOURCE: &str = r###"
// assume(false) in a comment, and "admit()" in a string.
verus! {
#[verifier::external_body]
pub fn read_msr(msr: u32) -> u64 { unimplemented!() }

pub mod port {
    pub struct Port<'a>(&'a u8);
    impl<'a, T> Trait<T> for Port<'a> {
        #[verifier(external_body)]
        fn write(&self) {}
    }
}

pub assume_specification<T>[ <[T]>::len ](s: &[T]) -> usize;

proof fn lemma(x: impl Fn()) {
    let quote = '"';
    let raw = r#"assume(true) "#;
    /* nested /* comment */ admit(); */
    assume(false);
    admit();
}
} // verus!
"###;

#[test]
fn finds_annotations_outside_comments_and_literals() {
    let module = ["hv_x".to_owned(), "msr".to_owned()];
    let found: Vec<_> = (scan(SOURCE, &module).unwrap().into_iter())
        .map(|f| (f.kind, f.item, f.line))
        .collect();
    let expected = [
        ("external_body", "hv_x::msr::read_msr", 4),
        ("external_body", "hv_x::msr::port::Port::write", 10),
        ("assume_specification", "<[T]>::len", 15),
        ("assume", "hv_x::msr::lemma", 21),
        ("admit", "hv_x::msr::lemma", 22),
    ];
    let expected: Vec<_> = (expected.into_iter())
        .map(|(kind, item, line)| (kind, item.to_owned(), line))
        .collect();
    assert_eq!(found, expected);
}
