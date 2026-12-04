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
        (
            "external_body",
            "<hv_x::msr::port::Port as Trait>::write",
            10,
        ),
        ("assume_specification", "<[T]>::len", 15),
        ("assume", "hv_x::msr::lemma", 21),
        ("admit", "hv_x::msr::lemma", 22),
    ];
    let expected: Vec<_> = (expected.into_iter())
        .map(|(kind, item, line)| (kind, item.to_owned(), line))
        .collect();
    assert_eq!(found, expected);
}

#[test]
fn matches_attribute_paths_in_every_scope_but_not_text() {
    let source = r#"
/// verifier::external_body, in a doc comment.
#[doc = "verifier::external_body"]
fn ordinary() {}

#[verifier::external]
fn excluded() {}

trait Device {
    #[verifier::external_body]
    fn reset() {}
}

#[cfg_attr(verus_keep_ghost, verifier::external_body)]
fn gated() {}
"#;
    let found: Vec<_> = (scan(source, &["hv_x".to_owned()]).unwrap().into_iter())
        .map(|f| (f.kind, f.item))
        .collect();
    let expected = [
        ("external", "hv_x::excluded"),
        ("external_body", "hv_x::Device::reset"),
        ("external_body", "hv_x::gated"),
    ];
    let expected: Vec<_> = (expected.into_iter())
        .map(|(kind, item)| (kind, item.to_owned()))
        .collect();
    assert_eq!(found, expected);
}

#[test]
fn finds_axioms_which_carry_no_attribute() {
    let source = r#"
verus! {
pub uninterp spec fn f(x: int) -> int;

pub axiom fn axiom_f_zero(x: int)
    ensures
        f(x) == 0,
;

pub broadcast axiom fn axiom_f_one(x: int)
    ensures
        #[trigger] f(x) == 1,
;

proof fn lemma() {}
}
"#;
    let found: Vec<_> = (scan(source, &["hv_x".to_owned()]).unwrap().into_iter())
        .map(|f| (f.kind, f.item, f.line))
        .collect();
    let expected = [
        ("axiom", "hv_x::axiom_f_zero".to_owned(), 5),
        ("axiom", "hv_x::axiom_f_one".to_owned(), 10),
    ];
    assert_eq!(found, expected);
}

/// The (kind, item) pairs that `scan` finds in `source`, a file of the crate `hv_x`.
fn kinds_and_items(source: &str) -> Vec<(&'static str, String)> {
    (scan(source, &["hv_x".to_owned()]).unwrap().into_iter())
        .map(|f| (f.kind, f.item))
        .collect()
}

fn pairs(expected: &[(&'static str, &str)]) -> Vec<(&'static str, String)> {
    (expected.iter())
        .map(|&(kind, item)| (kind, item.to_owned()))
        .collect()
}

#[test]
fn an_attribute_names_the_item_it_annotates_whatever_its_kind() {
    let source = r#"
#[verifier::external]
impl Device for Port {
    fn reset() {}
}

#[verifier::external]
mod raw {
    pub fn helper() {}
}

#[verifier::external]
const LIMIT: u64 = 1;

#[verifier::external]
static mut COUNTER: u64 = 0;

#[verifier::external_body]
#[inline]
pub(crate) const unsafe extern "C" fn twice(x: u64) -> u64 { x * 2 }

fn unrelated() {}
"#;
    let expected = [
        ("external", "<hv_x::Port as Device>"),
        ("external", "hv_x::raw"),
        ("external", "hv_x::LIMIT"),
        ("external", "hv_x::COUNTER"),
        ("external_body", "hv_x::twice"),
    ];
    assert_eq!(kinds_and_items(source), pairs(&expected));
}

#[test]
fn finds_inner_attributes_and_verus_verify() {
    let source = r#"
#![verifier::external]

mod inner {
    #![verifier::external]
}

#[verus_verify(external_body)]
fn outside_verus() {}

#[verus_verify(external_fn_specification, rlimit(20))]
fn specified() {}

#[verus_verify(rlimit(20))]
fn verified() {}

fn indexed() -> u8 { vec![1][0] }

#[r#verifier::r#external_body]
fn raw_path() {}

#[r#verus_verify(r#external_body)]
fn raw_verify() {}
"#;
    let expected = [
        ("external", "hv_x"),
        ("external", "hv_x::inner"),
        ("external_body", "hv_x::outside_verus"),
        ("external_fn_specification", "hv_x::specified"),
        ("external_body", "hv_x::raw_path"),
        ("external_body", "hv_x::raw_verify"),
    ];
    assert_eq!(kinds_and_items(source), pairs(&expected));
}

#[test]
fn a_macro_body_trusts_as_the_macro() {
    let source = r#"
macro_rules! trusted {
    ($name:ident) => {
        #[verifier::external_body]
        fn $name() {}
        proof fn $name_lemma() { assume(false); }
        pub assume_specification[ core::mem::swap::<u8> ](a: &mut u8, b: &mut u8);
    };
}

// What a macro passes on may hold a specification's generics and brackets.
macro_rules! generic {
    ($($generics:tt)*) => {
        pub assume_specification $($generics)* [ core::mem::swap::<u8> ](a: &mut u8, b: &mut u8);
    };
}

// Or close the generic arguments that the macro opens, and give the rest, even before a `>`.
macro_rules! tail {
    ($($tail:tt)*) => { pub assume_specification< $($tail)* };
}
macro_rules! compared {
    ($($tail:tt)*) => { pub assume_specification< $($tail)* const FLAG: bool = 2 > 1; };
}

// An attribute that the macro builds from what it's given may be any trusting one.
macro_rules! kind {
    ($kind:ident) => { #[verifier::$kind] pub fn unchecked() {} };
}
macro_rules! whole {
    ($attr:meta) => { #[$attr] pub fn unchecked() {} };
}
macro_rules! qualified {
    ($kind:ident) => { #[verus_builtin_macros::verus_verify($kind)] pub fn unchecked() {} };
}
macro_rules! token {
    ($attr:tt) => { # $attr pub fn unchecked() {} };
}
macro_rules! raw {
    ($kind:ident) => { #[verus_builtin_macros::r#verus_verify($kind)] pub fn unchecked() {} };
}
macro_rules! introduced {
    ($hash:tt) => { $hash[verifier::external_body] pub fn unchecked() {} };
}
macro_rules! introduced_kind {
    ($hash:tt $kind:ident) => { $hash[verifier::$kind] pub fn unchecked() {} };
}
macro_rules! index {
    ($a:expr, $i:expr) => { $a[$i] + $a[0] };
}

// A matcher emits nothing, so its attributes annotate nothing, nested rules' too.
macro_rules! discard {
    (#[$attr:meta] $(#[verifier::external_body])* # $rest:tt) => {};
}
macro_rules! outer {
    () => { macro_rules! inner { (#[$attr:meta]) => {}; } };
}
macro_rules! documented {
    ($doc:literal) => { #[doc = $doc] pub fn documented() {} };
}

// A field of that name specifies nothing, accessed or declared.
macro_rules! field {
    ($x:expr) => { $x.assume_specification + $x.assume_specification[0] };
}
macro_rules! fields {
    () => { struct S { assume_specification: [u8; 1] } };
}

trusted!(first);
"#;
    let expected = [
        ("external_body", "hv_x::trusted!"),
        ("assume", "hv_x::trusted!"),
        ("assume_specification", "hv_x::trusted!"),
        ("assume_specification", "hv_x::generic!"),
        ("assume_specification", "hv_x::tail!"),
        ("assume_specification", "hv_x::compared!"),
        ("generated attribute", "hv_x::kind!"),
        ("generated attribute", "hv_x::whole!"),
        ("generated attribute", "hv_x::qualified!"),
        ("generated attribute", "hv_x::token!"),
        ("generated attribute", "hv_x::raw!"),
        ("external_body", "hv_x::introduced!"),
        ("generated attribute", "hv_x::introduced_kind!"),
    ];
    assert_eq!(kinds_and_items(source), pairs(&expected));
}

#[test]
fn assume_specification_keeps_the_spaces_between_words() {
    let source = r#"
verus! {
pub assume_specification[ <u64 as Clone>::clone ](x: &u64) -> u64;
pub assume_specification<T>[ core::mem::swap::<T> ](a: &mut T, b: &mut T);
}
"#;
    let expected = [
        ("assume_specification", "<u64 as Clone>::clone"),
        ("assume_specification", "core::mem::swap::<T>"),
    ];
    assert_eq!(kinds_and_items(source), pairs(&expected));
}

#[test]
fn a_trait_method_and_an_inherent_one_have_different_paths() {
    let source = r#"
impl Dev {
    #[verifier::external_body]
    fn reset(&self) {}
}

impl<T> device::Reset<T> for Dev {
    #[verifier::external_body]
    fn reset(&self) {}
}
"#;
    let expected = [
        ("external_body", "hv_x::Dev::reset"),
        ("external_body", "<hv_x::Dev as device::Reset>::reset"),
    ];
    assert_eq!(kinds_and_items(source), pairs(&expected));
}
