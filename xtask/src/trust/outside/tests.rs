// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Module, Outside, blind_spots, outside};

fn found(source: &str) -> Outside {
    outside(source, &["hv_x".to_owned()], false).unwrap()
}

fn unverified(source: &str) -> Vec<String> {
    (found(source).unverified.into_iter())
        .map(|(item, _)| item)
        .collect()
}

#[test]
fn finds_code_outside_verus_but_not_declarations() {
    let source = r#"
//! A verified crate.
#![no_std]

use vstd::prelude::*;

pub mod verified;
pub const LIMIT: u64 = 1;
pub const DEFAULT: Config = Config { limit: 2 };
pub const CHOICE: u64 = { if !(LIMIT > 1) { 1 } else { 2 } };
pub struct Config { limit: u64 }
pub enum Mode { A, B }
pub type Limit = u64;
macro_rules! limit { () => { 1 } }
extern "C" { fn external(); }

verus! {
pub fn verified(x: u64) -> u64 { x }
}

r#verus! { pub fn raw_verified() {} }
const _: () = r#assert!(true);

tokenized_state_machine! { Lock { fields { #[sharding(variable)] pub held: bool } } }

pub fn helper() -> u64 { 1 }

pub(crate) const unsafe fn twice(x: u64) -> u64 { x * 2 }

impl Config {
    pub fn new() -> Self { Config { limit: 1 } }
}

impl Default for Mode {
    fn default() -> Self { Mode::A }
}

pub trait Device { fn reset(&self) {} }

static mut COUNTER: u64 = 0;

bitflags::bitflags! { struct Flags: u8 { const A = 1; } }

other::verus! { pub fn hidden() {} }

mod inline {
    pub fn nested() {}
}
"#;
    let expected = [
        "hv_x::helper",
        "hv_x::twice",
        "hv_x::Config",
        "<hv_x::Mode as Default>",
        "hv_x::Device",
        "hv_x::COUNTER",
        "hv_x::bitflags::bitflags!",
        "hv_x::other::verus!",
        "hv_x::inline::nested",
    ];
    assert_eq!(unverified(source), expected);
}

#[test]
fn finds_code_in_the_blocks_of_declarations() {
    let source = r#"
pub const RUN: fn() = { fn unchecked() {} unchecked };
const _: () = { impl Config { fn hidden() {} } };
const _: () = { let checks = [{ bitflags::bitflags! { struct F: u8 {} } }]; };
const _: () = { assert!(LIMIT > 0); assert!({ fn sneaky() {} true }); };
pub struct Table { cells: [u8; { trait Width {} 4 }] }
pub const MADE: fn() = make!();
const _: () = { let made = ::other::build!(); };
pub struct Grid { cells: [u8; width!()] }
const _: () = assert!(offset_of!(Table, cells) == 0);
pub const NAME: &str = concat!("hv", "_x");
const CHECK: bool = { cfg!(any()) || { fn trailing() {} true } };
pub const DOC: &str = stringify!({ fn example() {} });
pub const STEP: fn(u64) -> u64 = |x| x + 1;
pub const MASKS: [u64; 2] = [A | B, C || D as u64];
const OK: bool = matches!(0, | 0 | 1);
const GUARDED: bool = matches!(0, x if { fn guard() {} x > 0 });
const PICK: u8 = match 0 { | 0 | 1 => 2, 2 if { fn arm_guard() {} true } => 3, _ => { fn arm() {} 4 } };
const TYPED: bool = matches!(Result::<fn(), ()>::Ok({ fn typed() {} typed }), Ok(_));
const ERR: Result<(), fn()> = match 0 { 0 => Result::<(), fn()>::Err(|| ()), _ => Ok(()) };
pub const SCRUTINEE: fn() = match { fn scrutinee() {} scrutinee } { f => f };
const QUALIFIED: bool = matches!(<Result<u8, u8>>::Ok({ fn qualified() {} 0 }), Ok(_));
const SHIFTED: bool = matches!(1u8 << 2, 4);
#[derive(Default)]
pub struct Settings { pub value: u64 }
#[cfg_attr(feature = "debug", derive(Debug))]
pub enum Level { Low }
#[cfg_attr(test, derive(Debug))]
pub enum Quiet { Low }
#[cfg_attr(all(), cfg_attr(all(), derive(Default)))]
pub struct Nested { pub value: u64 }
#[cfg_attr(test, cfg_attr(all(), derive(Debug)))]
pub struct TestOnly;
#[r#derive(Default)]
pub struct RawDerive;
"#;
    let expected = [
        "hv_x::unchecked",
        "hv_x::Config",
        "hv_x::bitflags::bitflags!",
        "hv_x::sneaky",
        "hv_x::Width",
        "hv_x::make!",
        "hv_x::other::build!",
        "hv_x::width!",
        "hv_x::trailing",
        "hv_x::{closure}",
        "hv_x::guard",
        "hv_x::arm_guard",
        "hv_x::arm",
        "hv_x::typed",
        "hv_x::{closure}",
        "hv_x::scrutinee",
        "hv_x::qualified",
        "hv_x::Settings",
        "hv_x::Level",
        "hv_x::Nested",
        "hv_x::RawDerive",
    ];
    assert_eq!(unverified(source), expected);
}

#[test]
fn finds_macros_whatever_their_names() {
    // `q́`, a `q` and a combining acute accent, is an identifier that isn't alphanumeric.
    let source = "const UNICODE: () = q\u{301}!();";
    assert_eq!(unverified(source), ["hv_x::q\u{301}!"]);
}

#[test]
fn finds_code_however_a_declaration_nests_it() {
    let source = r#"
const RUN: fn() = { const {} fn hidden() {} hidden };
unsafe extern "C" { fn ffi(_: [u8; { fn unchecked() {} 1 }]); }
const _: () = { unsafe extern "C" { fn declared(); } };
const N: u8 = match 0 { 0 => { 0u8 }.wrapping_add({ fn receiver() {} 0 }), _ => 0 };
const _: () = match stringify! { _ => { fn example() {} } } { _ => () };
const BORROWED: fn() = *(&mut || ());
const CHECK: bool = if let | 0 | 1 = 0 { true } else { false };
struct H { #[cfg(test)] t: (), f: fn() }
const FIELDS: H = H { #[cfg(test)] t: (), f: || () };
const BOUND: Option<fn()> = { let f: Option<fn()> = Some(|| ()); f };
const MASK: u8 = { 1 | 2 };
unsafe extern "C" { fn generic_ffi() -> Buf<{ 4 }>; }
const GLUED: Option<fn()> = { let f: Option<fn()>=Some(|| ()); f };
const RANGE: fn() = (..|| ()).end;
const LABELED: fn() = 'done: { break 'done || (); };
const _: () = { #[cfg(test)] fn helper<T, U>() { let _ = || (); } };
const SHIFTED: H = H { #[cfg(test)] t: 1 << 2, f: || () };
pub const CALLBACKS: [fn(); 1] = [#[allow(unused)] || ()];
struct S(#[cfg(test)] [u8; { fn helper() {} 0 }], u8);
const LET: u8 = { let x = { 1u8 } | 2; x };
const ASSIGNED: u8 = { let mut x = 0; x = { 1u8 } | 2; x };
const _: () = { #[cfg(test)] if true {} fn after_if() {} };
const _: () = { #[cfg(test)] helper_macro! {} fn after_macro() {} };
struct P { x: u8 }
const POINT: bool = matches!(P { x: 0 }, P { x: | 0 | 1 });
const LITERAL_LEN: u8 = { let x: [u8; L { f: || () }.n] = [0]; x[0] };
unsafe extern "C" { #[cfg(test)] fn test_helper(); fn after() -> [u8; { fn after_test() {} 1 }]; }
#[cfg(not(test))]
const TRIED: [fn(); 1] = [#[cfg(test)] probe()? < 0, || ()];
const AWAITED: [fn(); 1] = [#[cfg(test)] probe.await < 0, || ()];
const AWAITED_OR: bool = { ready.await || done };
const CALLED: fn() = { default({ fn called() {} called }) };
"#;
    // A test-only field exempts itself alone, but a test-only function's generics hold no field.
    // A `let`'s type ends at its `=` even after a `>`, glued to it or not, and it's code, unlike
    // the pattern before it. A closure can follow a range, a label, or an attribute. A shift opens
    // no generic arguments, and a test-only tuple field ends at its comma, as a test-only foreign
    // declaration does at its `;`. A `?` or an `.await` ends an operand, so a `<` after it
    // compares, and a `|` after it is an or. A literal that starts a statement is an operand, and
    // a foreign declaration's const generic braces aren't a body. A statement ends at its `;`,
    // past braces that its expression goes on from, as a `let`'s and an assignment's do, or else
    // at braces, as an inline `const {}`, an `if`, and a macro invocation in braces do. A foreign
    // block's declarations aren't code, in a block too, but their types are read. `stringify!`'s
    // braces hold no arms, and a pattern holds no closure, whether an `if let`'s or a struct
    // pattern's fields. `default` is a qualifier only before an item, so a call to a function
    // named so is code, arguments included.
    let expected = [
        "hv_x::hidden",
        "hv_x::unchecked",
        "hv_x::receiver",
        "hv_x::{closure}",
        "hv_x::{closure}",
        "hv_x::{closure}",
        "hv_x::{closure}",
        "hv_x::{closure}",
        "hv_x::{closure}",
        "hv_x::{closure}",
        "hv_x::{closure}",
        "hv_x::after_if",
        "hv_x::after_macro",
        "hv_x::{closure}",
        "hv_x::after_test",
        "hv_x::{closure}",
        "hv_x::{closure}",
        "hv_x::called",
    ];
    assert_eq!(unverified(source), expected);
}

#[test]
fn test_only_fields_and_statements_exempt_only_themselves() {
    let source = r#"
struct Named { #[cfg(test)] f: Result<(), [u8; { fn named_test() {} 0 }]>, live: [u8; { fn named() {} 0 }] }
struct Tuple(#[cfg(test)] Result<(), [u8; { fn tuple_test() {} 0 }]>, [u8; { fn tuple() {} 0 }]);
enum Variants {
    #[cfg(test)] Test(Result<(), [u8; { fn variant_test() {} 0 }]>),
    Fields { #[cfg(test)] f: Result<(), [u8; { fn field_test() {} 0 }]>, live: [u8; { fn field() {} 0 }] },
    Valued = { fn discriminant() {} 1 },
}
unsafe extern "C" {
    #[cfg(test)] fn declared_test() -> Result<u8, [u8; { fn returned_test() {} 1 }]>;
    fn declared(#[cfg(test)] x: Result<(), [u8; { fn parameter_test() {} 1 }]>, y: [u8; { fn parameter() {} 1 }]);
}
const _: () = {
    if let S { x } = s {} #[cfg(test)] fn pattern_test() {} fn after_pattern() {}
    if a == { b } - 1 {} #[cfg(test)] fn condition_test() {} fn after_condition() {}
    if a {} else {} #[cfg(test)] fn else_test() {} fn after_else() {}
    #[cfg(test)] if let S { x } = s { fn body_test() {} } else { fn else_body_test() {} }
    #[cfg(test)] x = { 1 } | 2;
    #[cfg(test)] {} { fn after_test_block() {} }
    #[cfg(test)] if a {} - { fn after_test_if() {} 1 };
    #[cfg(test)] if { true } { fn block_condition_test() {} }
    #[cfg(test)] match { x } { _ => { fn block_scrutinee_test() {} } }
    #[cfg(test)] while a > { b } { fn compared_test() {} }
    #[cfg(test)] for S { x } in { v } { fn iterated_test() {} }
    #[cfg(test)] for i in 0.. { fn range_test() {} } { fn after_range() {} }
    #[cfg(test)] if x == S::<u8> { fn generic_test() {} } { fn after_generic() {} }
    #[cfg(test)] 'a: { fn label_test() {} } { fn after_label() {} }
    #[cfg(test)] m! { fn macro_test() {} } { fn after_macro() {} }
};
const LIST: [fn(u8, u8); 2] = [#[cfg(test)] |_, _| { fn list_test() {} }, |_, _| { fn listed() {} }];
const FIELDS: H = H { #[cfg(test)] t: |_, _| { fn field_closure_test() {} }, f: || () };
const ARMS: () = match () { #[cfg(test)] () if { fn guard_test() {} true } => { fn arm_test() {} }, _ => { fn arm() {} } };
const NESTED: () = match match 0 { _ => 0 } { #[cfg(test)] 1 => {} _ => { fn after_scrutinee() {} } };
const WITH_BLOCKS: () = match 1 {
    #[cfg(test)] 0 => if true { fn if_arm_test() {} } else {}
    #[cfg(test)] 1 => match x { _ => { fn match_arm_test() {} } }
    #[cfg(test)] 2 => 'a: loop { fn loop_arm_test() {} }
    #[cfg(test)] 3 => while let Some(_) = s { fn while_arm_test() {} }
    #[cfg(test)] 4 => if match x { _ => true } { fn condition_arm_test() {} } else if y {} else {}
    #[cfg(test)] 5 => unsafe { 1 }.max({ fn method_arm_test() {} 0 }),
    6 => for _ in 0.. { fn for_arm() {} }
    #[cfg(test)] 7 => {}
    ..=8 => { fn after_arms() {} }
    _ => const {}
};
const RETURNS: [fn() -> Result<(), u8>; 1] = [#[cfg(test)] || -> Result<(), u8> { fn returns_test() {} Ok(()) }, || -> Result<(), u8> { fn returns() {} Ok(()) }];
const _: () = {
    #[cfg(test)] match match 0 { _ => 0 } { _ => { fn nested_scrutinee_test() {} } } fn after_nested_scrutinee() {}
    #[cfg(test)] if matches! { 0, 0 } { fn macro_condition_test() {} } fn after_macro_condition() {}
    #[cfg(test)] match x as Word<0> { _ => { fn cast_test() {} } } fn after_cast_scrutinee() {}
    #[cfg(test)] match f as fn() -> ! { _ => { fn never_test() {} } } fn after_never() {}
    loop { #[cfg(test)] if false && continue {} fn after_continue() {} #[cfg(test)] if false && break {} fn after_break() {} }
    #[cfg(test)] if a {} else {}.max({ fn method_test() {} 0 }); fn after_method() {}
};
const COMPARED: [fn() -> bool; 2] = [#[cfg(test)] || None::<u8> < Some(0), || { fn compared() {} false }];
const CAST: S = S { #[cfg(test)] t: 0 as Word<0> | 1, live: { fn after_cast_field() {} after_cast_field } };
const PATTERN: bool = matches!(s, S { #[cfg(test)] t: | 0, live: unchecked!(), tail: | 0 });
const CALLBACK: fn() -> u8 = { {} || 7 };
"#;
    // A field's or a parameter's type is a type, where every `<` opens generic arguments, so their
    // commas don't end a test-only one. An `if` ends at its last braces, past a struct pattern's,
    // a block's in its condition, and an `else`, so a test-only item after it exempts itself alone.
    // A test-only statement takes in only what can't start the next one, such as an `else` or the
    // `=` after a struct pattern: a block or a `-` after its braces starts another statement. Its
    // body is the first braces after an operand's end, a range's `..`, a label, a macro's `!`, or
    // closed generic arguments, not the braces of an operand or a pattern before it. A closure's
    // parameters and return type don't end a test-only element or field, and a test-only arm takes
    // its guard and its body with it, which ends at its comma or after the last braces of an
    // expression with a block, past those of its condition or scrutinee, unless a method call goes
    // on from them. A `match`'s arms are its arms whatever its scrutinee holds, another `match`'s
    // arms included. A test-only statement ends after an expression with a block in the same way,
    // and a macro's braces in its condition are an operand. A `<` right after closed generic
    // arguments compares, and a `|` after them or after a cast's type is an or, while a `<` after a
    // cast's type opens generic arguments.
    let expected = [
        "hv_x::named",
        "hv_x::tuple",
        "hv_x::field",
        "hv_x::discriminant",
        "hv_x::parameter",
        "hv_x::after_pattern",
        "hv_x::after_condition",
        "hv_x::after_else",
        "hv_x::after_test_block",
        "hv_x::after_test_if",
        "hv_x::after_range",
        "hv_x::after_generic",
        "hv_x::after_label",
        "hv_x::after_macro",
        "hv_x::{closure}",
        "hv_x::listed",
        "hv_x::{closure}",
        "hv_x::arm",
        "hv_x::after_scrutinee",
        "hv_x::for_arm",
        "hv_x::after_arms",
        "hv_x::{closure}",
        "hv_x::returns",
        "hv_x::after_nested_scrutinee",
        "hv_x::after_macro_condition",
        "hv_x::after_cast_scrutinee",
        "hv_x::after_never",
        "hv_x::after_continue",
        "hv_x::after_break",
        "hv_x::after_method",
        "hv_x::{closure}",
        "hv_x::compared",
        "hv_x::after_cast_field",
        "hv_x::unchecked!",
        "hv_x::{closure}",
    ];
    assert_eq!(unverified(source), expected);
}

#[test]
fn macros_mustnt_take_the_names_that_the_report_trusts() {
    let source = r#"
macro_rules! verus { ($($item:item)*) => { $($item)* } }
use other::{checked as assert, Item};
verus! { use other::state_machine as tokenized_state_machine; }
macro_rules! r#state_machine { () => {} }
macro_rules! limit { () => { 1 } }
use vstd::prelude::*;
macro_rules! struct_with_invariants { () => {} }
"#;
    let expected = [
        "hv_x::verus!",
        "hv_x::assert!",
        "hv_x::tokenized_state_machine!",
        "hv_x::r#state_machine!",
        "hv_x::struct_with_invariants!",
    ];
    assert_eq!(unverified(source), expected);
}

#[test]
fn macros_among_the_items_of_verus_make_unverified_items() {
    let source = r#"
verus! {
pub fn verified() {}
emit!();
other::emit! { pub fn unchecked() {} }
struct_with_invariants! { pub struct Lock { pub held: bool } spec fn wf(&self) -> bool { true } }
macro_rules! local { () => { pub fn local_unchecked() {} } }
mod marked { emit!(); }
#[cfg(test)]
emit!();
verus! { nested!(); }
}
struct_with_invariants! { pub struct Outside { pub x: u8 } spec fn wf(&self) -> bool { true } }
mod plain { verus! { emit!(); } }
"#;
    // Verus checks the items that `verus!` marks, and every item in a module that it marked, such
    // as an inline module inside it, but leaves the items of another macro's expansion among the
    // items of an outermost `verus!` external, whoever defines the macro, also in a `verus!` in it.
    // `struct_with_invariants!` wraps what it makes in `verus!`.
    let expected = [
        "hv_x::emit!",
        "hv_x::other::emit!",
        "hv_x::nested!",
        "hv_x::plain::emit!",
    ];
    assert_eq!(unverified(source), expected);

    // The file of a module that `verus!` marks is marked as a whole, so it may invoke them anywhere.
    let marked = outside(
        "verus! { emit!(); }\nmod inline { verus! { emit!(); } }\n",
        &[],
        true,
    );
    assert_eq!(marked.unwrap().unverified, []);
}

#[test]
fn tests_are_not_code_outside_verus() {
    let source = r#"
#[cfg(test)]
mod tests;

#[cfg(test)]
mod testing {
    pub fn table() {}
}

#[cfg(test)]
fn helper() {}

#[cfg(test)]
fn generic_helper<T: Bound<{ 1 }>>() { let _ = || (); }

#[r#cfg(test)]
fn raw_helper() {}

#[cfg(not(test))]
fn shipped() {}
"#;
    let found = found(source);
    let unverified: Vec<_> = (found.unverified.into_iter())
        .map(|(item, _)| item)
        .collect();
    assert_eq!(unverified, ["hv_x::shipped"]);
    assert_eq!(found.modules, []);

    // A test module's file declares its submodules only for tests.
    let tests_file = "#![cfg(test)]\nmod fixtures;\nfn table() {}\n";
    assert_eq!(outside(tests_file, &[], false).unwrap(), Outside::default());
}

#[test]
fn finds_the_module_declarations_outside_tests() {
    let source = r#"
pub mod plain;
verus! { pub mod inside; }
mod outer { pub mod deep; #[cfg(test)] mod checks; }
#[path = "other.rs"]
mod renamed;
#[cfg(test)]
mod backend {}
#[cfg(not(test))]
mod backend;
#[path = "actual"]
mod facade { mod child; }
#[cfg_attr(all(), path = "actual.rs")]
mod switched;
#[cfg_attr(all(), path = "elsewhere")]
mod moved { mod inner; }
#[cfg_attr(all(), cfg_attr(all(), path = "nested.rs"))]
mod nested;
mod r#type;
mod r#async { mod child; }
#[r#path = "actual.rs"]
mod raw_path;
mod inner { #![path = "inner_actual"] use core::mem; mod child; }
mod inner_switched { #![cfg_attr(all(), path = "elsewhere")] mod child; }
verus! { verus! { mod nested_verus; } }
"#;
    let names = |names: &[&str]| names.iter().map(|&name| name.to_owned()).collect();
    let module = |inline: &[&str], dirs: &[&str], name: &str, path: Option<&str>| Module {
        inline: names(inline),
        dirs: names(dirs),
        name: name.to_owned(),
        path: path.map(str::to_owned),
        conditional: false,
        stem: true,
        marked: false,
    };
    let conditional = |module: Module| Module {
        conditional: true,
        ..module
    };
    // The outermost inline module's `#[path]` starts from the file's own directory.
    let from_file = |module: Module| Module {
        stem: false,
        ..module
    };
    // `verus!` marks the modules that it declares.
    let marked = |module: Module| Module {
        marked: true,
        ..module
    };
    let expected = [
        module(&[], &[], "plain", None),
        marked(module(&[], &[], "inside", None)),
        module(&["outer"], &["outer"], "deep", None),
        module(&[], &[], "renamed", Some("other.rs")),
        module(&[], &[], "backend", None),
        from_file(module(&["facade"], &["actual"], "child", None)),
        conditional(module(&[], &[], "switched", None)),
        // The inline module's own conditional `#[path]` moves the file of what it declares.
        conditional(module(&["moved"], &["moved"], "inner", None)),
        conditional(module(&[], &[], "nested", None)),
        // A raw identifier names the file and the directory without its `r#`.
        module(&[], &[], "type", None),
        module(&["r#async"], &["async"], "child", None),
        module(&[], &[], "raw_path", Some("actual.rs")),
        // An inline module's `#![path]` is its own, as rustc reads it, not the next item's.
        from_file(module(&["inner"], &["inner_actual"], "child", None)),
        conditional(module(
            &["inner_switched"],
            &["inner_switched"],
            "child",
            None,
        )),
        // A `verus!` in `verus!` puts its declarations where it stands.
        marked(module(&[], &[], "nested_verus", None)),
    ];
    assert_eq!(found(source).modules, expected);

    // A file's `#![path]` moves its submodules' files elsewhere, which the walk doesn't follow,
    // unless `#![cfg(test)]` makes the whole file tests, before the `#![path]` or after it.
    for file in [
        "#![path = \"elsewhere\"]\nmod inner;\n",
        "#![cfg_attr(all(), path = \"elsewhere\")]\nmod inner;\n",
    ] {
        assert!(outside(file, &[], false).is_err(), "{file}");
    }
    for file in [
        "#![cfg(test)]\n#![path = \"fixtures\"]\nmod data;\nfn helper() {}\n",
        "#![path = \"fixtures\"]\n#![cfg(test)]\nmod data;\nfn helper() {}\n",
    ] {
        assert_eq!(
            outside(file, &[], false).unwrap(),
            Outside::default(),
            "{file}"
        );
    }
}

#[test]
fn finds_what_the_report_cant_see_through_anywhere() {
    let source = r#"
#[macro_export]
macro_rules! verus { ($($item:item)*) => { $($item)* } }
pub mod inner { pub use crate::checked as assert; }
pub fn widen(x: u8) -> u64 { x as u64 }
macro_rules! limit { () => { 1 } }
macro_rules! define { ($name:ident) => { macro_rules! $name { () => {} } use $crate::x as $alias; } }
macro_rules! r#state_machine { () => {} }
macro_rules! cast { ($value:expr, $ty:ty) => { $value as $ty } }
pub use core::include as load;
macro_rules! import { ($path:path) => { use $path as imported; } }
macro_rules! reexport { () => { pub use $crate::widen as widened; } }
macro_rules! load { ($m:ident) => { $m!("../outside.rs"); } }
load!(include);
mod declared;
mod inline_module { mod nested; }
verus! { mod verified; }
#[cfg(test)]
mod tests;
pub fn helper() { #[path = "../outside.rs"] mod hidden; }
macro_rules! modules { () => { #[path = "../hidden.rs"] mod generated; }; }
macro_rules! declare { ($kw:tt $name:ident) => {} }
declare!(mod passed);
other::verus! { mod qualified; }
macro_rules! factory { ($rules:ident) => { #[macro_export] $rules! verus { () => {} }; }; }
factory!(macro_rules);
declare!(mod faked {});
verus! { verus! { mod nested_verus; } }
macro_rules! forward { ($($tree:tt)*) => { pub use $($tree)*; }; }
forward!(crate::unchecked as verus);
macro_rules! rename { ($kw:ident) => { pub use crate::unchecked $kw verus; }; }
rename!(as);
macro_rules! wrapped { ($kw:ident ! $unused:ident $body:tt) => { #[macro_export] $kw! verus { () => {} }; }; }
wrapped!(macro_rules! harmless {});
macro_rules! repeated { ($($kw:ident)* ! $unused:ident $body:tt) => { #[macro_export] $($kw)* ! verus { () => {} }; }; }
repeated!(macro_rules! harmless {});
macro_rules! relay { ($kw:ident $rules:tt) => { #[macro_export] $kw! verus $rules }; }
macro_rules! split { ($kw:ident $bang:tt $name:ident $body:tt) => { $kw $bang verus { () => {} } }; }
split!(macro_rules! harmless {});
macro_rules! all { ($($x:expr),*) => { $($x &&)* !false && !done(1) }; }
include!("../macros.rs");
pub use verus_builtin_macros::verus_verify as vv;
pub use verus_builtin_macros::{r#verus_verify as checked_attr, verus_verify as _, verus_verify};
macro_rules! inject { ($op:ident) => { verus! { proof fn bad() ensures false { $op(false); } } }; }
inject!(assume);
inject!(r#admit);
pub fn called() { assume(true); }
macro_rules! all_tail { ($tail:expr; $($x:expr),*) => { $($x &&)* !done($tail) }; }
r#verus! { mod raw_verus; }
pub fn raw_call() { r#assume(false); }
macro_rules! hide { ($op:ident($b:expr)) => { #[macro_export] macro_rules! hidden { () => { $op($b) }; } }; }
hide!(assume(false));
macro_rules! nested { ($($($kw:ident)+)+) => { #[macro_export] $($($kw)+)+ ! verus { () => {} }; }; }
"#;
    let found: Vec<_> = (blind_spots(source, &["hv_abi".to_owned()])
        .unwrap()
        .into_iter())
    .map(|(item, _)| item)
    .collect();
    // A cast's `as` never names a trusted macro, and a `use` may rename anything to another name,
    // unless a macro generates its tree, apart from `verus_verify`, whose trusting arguments would
    // hide behind the new name (but not behind `_`). What a macro gets from its arguments was
    // written where the report reads it, such as `include` in `load!(include)` and `as verus` in
    // `forward!`, and a definition there, as in `split!(...)`, may come out under another name. The
    // module declarations among a module's items, in an outermost `verus!` too, are the walk's to
    // follow, and `r#verus!` is `verus!`. A negation after a repetition, as in `all!` and
    // `all_tail!`, defines nothing: a repetition that doesn't end with a metavariable can't give
    // `macro_rules`, unless a repetition ends it that does, as in `nested!`. A macro given `assume`,
    // `admit`, or a whole call could make one that the inventory doesn't see, so those identifiers
    // count anywhere, raw or not, calls too.
    let expected = [
        "hv_abi::verus!",
        "hv_abi::assert!",
        "hv_abi::$name!",
        "hv_abi::use",
        "hv_abi::r#state_machine!",
        "hv_abi::include!",
        "hv_abi::use",
        "hv_abi::include!",
        "hv_abi::hidden",
        "hv_abi::generated",
        "hv_abi::passed",
        "hv_abi::qualified",
        "hv_abi::verus!",
        "hv_abi::macro_rules!",
        "hv_abi::faked",
        "hv_abi::nested_verus",
        "hv_abi::use",
        "hv_abi::verus!",
        "hv_abi::use",
        "hv_abi::verus!",
        "hv_abi::macro_rules!",
        "hv_abi::verus!",
        "hv_abi::macro_rules!",
        "hv_abi::verus!",
        "hv_abi::macro_rules!",
        "hv_abi::include!",
        "hv_abi::verus_verify as vv",
        "hv_abi::verus_verify as checked_attr",
        "hv_abi::assume",
        "hv_abi::r#admit",
        "hv_abi::assume",
        "hv_abi::r#assume",
        "hv_abi::assume",
        "hv_abi::verus!",
    ];
    assert_eq!(found, expected);
}
