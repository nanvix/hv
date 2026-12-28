// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Found, Reference, assembly, references, string};

/// The uses that [`references`] finds in `source`, a verified crate's file: line, name, and
/// whether it's assembly's.
fn uses(source: &str) -> Vec<(usize, &'static str, bool)> {
    let found = references(source, true).expect("the source tokenizes");
    (found.uses.into_iter())
        .map(|reference| (reference.line, reference.name, reference.assembly))
        .collect()
}

/// Where [`references`] finds that `source`, a verified crate's file, brings in code that the scan
/// doesn't read.
fn unread(source: &str) -> Vec<(usize, String)> {
    references(source, true)
        .expect("the source tokenizes")
        .unread
}

#[test]
fn identifiers_and_the_words_of_assembly_are_uses() {
    let source = r#"
use hv_intrinsics::vmx::{vmlaunch, r#vmwrite};
fn enter(gprs: &mut Gprs) {
    unsafe { hv_intrinsics::vmx::vmresume(gprs) };
}
naked_asm!("push rbp", "VMLAUNCH");
core::arch::asm!("nop\nvmresume", options(nostack));
global_asm!(r"call vm_enter");
asm!("vmwriteq {}, {}", in(reg) value, in(reg) field, options(att_syntax));
"#;
    assert_eq!(
        uses(source),
        [
            (2, "vmlaunch", false),
            (2, "vmwrite", false),
            (4, "vmresume", false),
            (6, "vmlaunch", true),
            (7, "vmresume", true),
            (8, "vm_enter", true),
            (9, "vmwrite", true),
        ]
    );
}

#[test]
fn comments_other_literals_and_other_names_are_not_uses() {
    let source = r#"
//! hv enters guests with VMLAUNCH and VMRESUME.
/// Writes the VMCS with `vmwrite`.
fn log() {
    // vmlaunch
    /* vmresume */
    println!("vmlaunch failed");
    let names = ["VMWRITE", "vm_enter"];
    let instruction = Instruction::Vmlaunch;
    let vmwrite_count = 0;
}
"#;
    assert_eq!(uses(source), []);
}

#[test]
fn a_register_is_restricted_in_assembly_alone() {
    let source = r#"
fn switch(cr2: u64, dr6: u64) {
    cr::write_cr2(cr2);
    dr::write_dr(0, 0);
    dr::write_dr6(dr6);
    let dr0 = dr::read_dr(0);
    asm!("mov cr2, {}", in(reg) cr2);
    asm!("movq {}, %DB3", in(reg) dr0, options(att_syntax));
    asm!("mov {dr6}, dr6", dr6 = out(reg) _);
    asm!("mov DR4, {}", in(reg) dr6);
    asm!("mov db5, {}", in(reg) 0x400);
    asm!("mov dr7, {}", in(reg) 0x400);
}
"#;
    assert_eq!(
        uses(source),
        [
            (3, "write_cr2", false),
            (4, "write_dr", false),
            (5, "write_dr6", false),
            (7, "cr2", true),
            (8, "db3", true),
            (9, "dr6", true),
            (9, "dr6", true),
            (10, "dr4", true),
            (11, "db5", true),
        ]
    );
}

#[test]
fn vmrun_is_restricted_in_assembly_alone() {
    let source = r#"
use hv_hwspec::svm::vmrun::{self, vmcb_modeled};
fn enter(vmrun: Vmrun, gprs: &mut Gprs) {
    unsafe { svm_enter(gprs, vmcb) };
    unsafe { svm::vmrun_guest(gprs, vmcb, host, None, switch, None) };
    asm!("VMRUN rax", in("rax") vmcb);
    naked_asm!("clgi\nvmrun", "vmsave");
    global_asm!("rep vmrun");
}
"#;
    assert_eq!(
        uses(source),
        [
            (4, "svm_enter", false),
            (5, "vmrun_guest", false),
            (6, "vmrun", true),
            (7, "vmrun", true),
            (8, "vmrun", true),
        ]
    );
}
#[test]
fn a_register_whose_number_a_template_is_given_is_unread() {
    let source = r#"
fn switch(value: u64) {
    asm!("mov dr{n}, {}", in(reg) value, n = const 0);
    asm!("mov {}, %CR{}", out(reg) _, const 2, options(att_syntax));
    global_asm!(".macro put n", "mov db\\n, rax", ".endm");
    asm!("mov {dr}, {cr}", dr = out(reg) _, cr = in(reg) value);
}
"#;
    let found: Vec<_> = unread(source);
    let expected = [(3, "dr{n}"), (4, "CR{}"), (5, "db\\n")];
    assert_eq!(found, expected.map(|(line, what)| (line, what.to_owned())));
}

#[test]
fn tests_are_not_uses() {
    let source = r#"
#[cfg(test)]
mod tests {
    fn enter() { vmlaunch(); }
}
#[cfg(test)]
pub(crate) unsafe fn helper() { vmresume(); }
#[cfg(test)]
use hv_intrinsics::vmx::vmwrite;
mod inline {
    #![cfg(test)]
    fn enter() { vm_enter(); }
}
fn production() { vmwrite(); }
"#;
    assert_eq!(uses(source), [(14, "vmwrite", false)]);
    assert_eq!(uses("#![cfg(test)]\nfn enter() { vmlaunch(); }\n"), []);
}

#[test]
fn a_test_only_statement_is_code() {
    // Where a statement ends is harder to tell than where an item does, so it counts.
    let source = "fn enter() {\n    #[cfg(test)]\n    vmlaunch();\n}\n";
    assert_eq!(uses(source), [(3, "vmlaunch", false)]);
}

#[test]
fn test_attributes_in_macro_input_or_on_a_binding_hide_nothing() {
    // A macro may drop the attribute and use what follows it, or use the attribute's own tokens,
    // and `union` is a name in a pattern.
    let source = r#"
macro_rules! call {
    (#![cfg(test)] $f:path) => { unsafe { $f(0, 0) } };
}
fn enter(x: u8) {
    call!(#![cfg(test)] hv_intrinsics::vmx::vmwrite);
    wrap!(#[cfg(test)] fn helper() {} hv_intrinsics::vmx::vmlaunch);
    match x {
        #[cfg(test)]
        union => (),
        _ => unsafe { core::arch::asm!("vmresume") },
    }
    match x {
        #[cfg(test)]
        union if x > 1 => (),
        _ => unsafe { core::arch::asm!("vmlaunch") },
    }
    match x {
        #[cfg(test)]
        union if <u8 as Default>::default() == x => (),
        _ => unsafe { core::arch::asm!("vmwrite") },
    }
    match x {
        #[cfg(test)]
        union if { x > 1 } => (),
        _ => unsafe { core::arch::asm!("vmresume") },
    }
}
#[cfg(test)]
union Words<T> { vmwrite: T }
#[cfg(test)]
union Bytes where u8: Copy { vmlaunch: u8 }
macro_rules! inner {
    (#![$f:path]) => { unsafe { $f(0, 0) } };
}
inner!(#![hv_intrinsics::vmx::vmwrite]);
"#;
    assert_eq!(
        uses(source),
        [
            (6, "vmwrite", false),
            (7, "vmlaunch", false),
            (11, "vmresume", true),
            (16, "vmlaunch", true),
            (21, "vmwrite", true),
            (26, "vmresume", true),
            (36, "vmwrite", false)
        ]
    );
}

#[test]
fn every_word_of_an_assembly_file_is_a_use() {
    let source = "entry:\n    VMLAUNCH\n    # vmresume, then vm_enter\n    vmwritel %eax, %ebx\n    \
                  .byte 0x0f, 0x01, 0xc2\n";
    let found: Vec<_> = (assembly(source).uses.into_iter())
        .map(|reference| (reference.line, reference.name))
        .collect();
    assert_eq!(
        found,
        [
            (2, "vmlaunch"),
            (3, "vmresume"),
            (3, "vm_enter"),
            (4, "vmwrite")
        ]
    );
    assert_eq!(
        assembly(source).privileged,
        [(2, "vmlaunch"), (3, "vmresume"), (4, "vmwrite")]
    );
    assert_eq!(
        assembly(
            "    .INCLUDE \"vmx.s\"\n#  include \"vmx.h\"\n#include_next \"vmx.h\"\n\
             %:embed \"key.bin\"\n#Import \"vmx.h\"\n"
        )
        .unread,
        [
            (1, ".include".to_owned()),
            (2, "include".to_owned()),
            (3, "#include_next".to_owned()),
            (4, "embed".to_owned()),
            (5, "#import".to_owned())
        ]
    );
}

#[test]
fn privileged_instructions_are_words_of_assembly_and_intrinsics() {
    let source = r#"
fn run() {
    asm!("mov {}, cr3", "wrmsr", out(reg) value, options(nostack));
    core::arch::asm!("outb %al, %dx\nLGDTQ ({0})", in(reg) table, options(att_syntax));
    naked_asm!("mov {dr7}, dr7", "cli; hlt", dr7 = sym SAVED);
    global_asm!(".section .text.hv_cr3, \"ax\"", "inc rax", "into", "rdtsc", "iretq");
    unsafe { core::arch::x86_64::_xsetbv(0, 7) };
    let wrmsr = msr::write(0x48, 0);
    // cli, then hlt
    println!("hlt");
}
#[cfg(test)]
fn probe() {
    asm!("hlt");
}
"#;
    let found = references(source, true).expect("the source tokenizes");
    assert_eq!(
        found.privileged,
        [
            (3, "cr3"),
            (3, "wrmsr"),
            (4, "out"),
            (4, "lgdt"),
            (5, "dr7"),
            (5, "dr7"),
            (5, "cli"),
            (5, "hlt"),
            (7, "xsetbv"),
        ]
    );
}

#[test]
fn code_from_where_the_scan_does_not_read_is_unread() {
    let source = r#"
include!("entry.rs");
mod listed;
mod inline {
    mod nested;
}
verus! {
    mod ghost;
}
fn enter() {
    #[path = "entry.rs"]
    mod entry;
    core::include!(concat!(env!("OUT_DIR"), "/entry.rs"));
}
macro_rules! declare {
    ($name:ident) => { mod $name; };
}
global_asm!(include_str!("entry.inc"));
macro_rules! enter {
    ($instruction:literal) => { asm!($instruction) };
}
global_asm!(".include \"entry.s\"");
core::arch::asm!(concat!("vm", "launch"), options(nostack));
global_asm!("jmp {to}", to = const BASE + offset_of!(Parameters, entry), options(att_syntax));
macro_rules! read {
    ($low:ident) => { asm!(#[cfg(all())] "rdtsc", out("eax") $low, sym $crate::tsc) };
}
use core::arch::{asm as run, global_asm as _};
asm!("/* {size} */", size = const core::mem::size_of::<Result<u8, u16>>());
"#;
    let expected = [
        (2, "include!"),
        (12, "mod"),
        (13, "include!"),
        (16, "mod"),
        (18, "include_str!"),
        (20, "$instruction"),
        (22, ".include"),
        (23, "concat!"),
        (28, "asm as run"),
    ];
    let expected: Vec<_> = (expected.into_iter())
        .map(|(line, what)| (line, what.to_owned()))
        .collect();
    assert_eq!(unread(source), expected);
    assert_eq!(uses(source), []);
}

#[test]
fn verus_is_another_macro_outside_the_verified_crates() {
    // Only a verified crate can't give the name to a macro of its own, which may drop the
    // attribute or put the module elsewhere.
    let source = r#"
macro_rules! verus {
    (#[cfg(test)] fn $f:ident() $b:block) => { unsafe fn $f() $b };
}
verus! {
    #[cfg(test)]
    fn enter() { core::arch::asm!("vmlaunch"); }
}
verus! {
    mod entry;
}
"#;
    let found = references(source, false).expect("the source tokenizes");
    let vmlaunch = Reference {
        line: 7,
        name: "vmlaunch",
        assembly: true,
    };
    assert_eq!(found.uses, [vmlaunch]);
    assert_eq!(found.unread, [(10, "mod".to_owned())]);
    let verified = references(source, true).expect("the source tokenizes");
    assert_eq!(verified, Found::default());
}

#[test]
fn an_attribute_macro_gets_its_item_and_its_tokens_as_input() {
    // An attribute macro gets its item before the `cfg`s inside it, and may drop one or put a module
    // in a file, but not before the item's own; it gets its attribute's tokens too. Only rustc's
    // inert attributes are no macros: an import can shadow the prelude's `derive`, and under
    // `#![no_implicit_prelude]`, a tool's path is any path. An item ends past its signature's
    // macros, as in `-> unit!{}`.
    let source = r#"
#[entry]
fn main() {
    #[cfg(test)]
    fn helper() { hv_intrinsics::vmx::vmlaunch(); }
}
#[cfg_attr(all(), hide)]
mod hidden {
    #[cfg(test)]
    use hv_intrinsics::vmx::vmresume;
}
use attrs::strip_cfg as derive;
#[derive]
fn shadowed() {
    #[cfg(test)]
    fn helper() { hv_intrinsics::vmx::vmwrite(); }
}
extern crate attrs as clippy;
#[clippy::strip_cfg]
fn tool() {
    #[cfg(test)]
    fn helper() { hv_intrinsics::vmx::vm_enter(); }
}
#[rewrite]
fn signature() -> unit!{} {
    #[cfg(test)]
    fn helper() { hv_intrinsics::vmx::vmresume(); }
}
#[inline]
#[unsafe(no_mangle)]
#[cfg_attr(test, allow(dead_code))]
fn kept() {
    #[cfg(test)]
    fn helper() { hv_intrinsics::vmx::vm_enter(); }
}
#[entry]
#[cfg(test)]
fn test_only() -> unit!{} { hv_intrinsics::vmx::vm_enter(); }
"#;
    let scan = |source: &str, verified| {
        let found = references(source, verified).expect("the source tokenizes");
        let uses: Vec<_> = (found.uses.into_iter())
            .map(|reference| (reference.line, reference.name))
            .collect();
        (uses, found.unread)
    };
    let uses = vec![
        (5, "vmlaunch"),
        (10, "vmresume"),
        (16, "vmwrite"),
        (22, "vm_enter"),
        (27, "vmresume"),
    ];
    assert_eq!(scan(source, false), (uses, vec![(8, "mod".to_owned())]));
    // In a verified crate, no attribute macro but Verus's runs.
    assert_eq!(scan(source, true), (vec![], vec![]));
    // Whatever its item, in any crate.
    let source =
        "#[emit(#[cfg(test)] fn f() { hv_intrinsics::vmx::vmwrite(); })]\nplaceholder!();\n";
    for verified in [false, true] {
        assert_eq!(scan(source, verified), (vec![(1, "vmwrite")], vec![]));
    }
}

#[test]
fn words_that_assembly_pastes_together_are_unread() {
    // A word that's partly a macro's argument, a counter, a separator, or an operand is unread
    // unless what's written of it rules out every name; one that's only such a part, as in `push
    // \n`, is spelled out where the scan reads it.
    let source = r#"
global_asm!(
    ".macro save n, a, b",
    "mov rax, dr\\n",
    "\\a\\()\\b",
    "h\\()lt",
    "exception_stub_\\n:",
    "push \\n",
    ".endm",
    ".irp n, 0, 1",
    "save \\n, wr, msr",
    ".endr",
);
asm!("mov cr{n}, rax", "{a}{b}", "jmp {to}", "{{vex}} nop", n = const 3);
asm!(".ALTMACRO", r"wr\@");
"#;
    let expected = [
        (4, "dr\\n"),
        (5, "\\a\\()\\b"),
        (6, "h\\()lt"),
        (14, "cr{n}"),
        (14, "{a}{b}"),
        (15, ".altmacro"),
        (15, "wr\\@"),
    ];
    let expected: Vec<_> = (expected.into_iter())
        .map(|(line, what)| (line, what.to_owned()))
        .collect();
    assert_eq!(unread(source), expected);
    // `##` pastes in an assembly file, which the C preprocessor reads, and not in a template.
    let file = "    mov rax, dr\\n\n#define PASTE(a, b) a ## b\n";
    assert_eq!(
        assembly(file).unread,
        [(1, "dr\\n".to_owned()), (2, "##".to_owned())]
    );
    assert_eq!(unread(r#"asm!("nop ## a comment");"#), []);
}

#[test]
fn unmangled_symbols_are_what_they_name() {
    // A `sym` operand pastes a symbol's name into assembly, as the name is written when rustc
    // doesn't mangle it, so the name can be a directive that includes a file, as here for `{d}`,
    // paste a word together, or make `.{s}` a directive.
    let source = r#"
#[unsafe(no_mangle)]
pub extern "C" fn hlt() {}
#[cfg_attr(target_os = "none", unsafe(no_mangle))]
static mut CR3: u64 = 0;
#[unsafe(export_name = "wrmsr")]
fn write() {}
#[unsafe(export_name = "vmwriteq")]
fn put() {}
unsafe extern "C" {
    #[link_name = "outb"]
    fn port(value: u8);
    safe fn invlpg(address: fn());
    static mut lgdt: u8;
}
fn halt() {
    hardware::hlt();
}
macro_rules! export {
    ($name:ident, $symbol:literal) => {
        #[unsafe(no_mangle)]
        fn $name() {}
        #[unsafe(export_name = $symbol)]
        fn other() {}
    };
}
unsafe extern "C" {
    #[link_name = ".include"]
    static directive: u8;
    #[link_name = "h\\()lt"]
    fn halted();
}
#[unsafe(no_mangle)]
static mri: u8 = 0;
global_asm!("{d} \"payload.inc\"", d = sym directive);
"#;
    let found = references(source, true).expect("the source tokenizes");
    assert_eq!(
        found.privileged,
        [
            (3, "hlt"),
            (5, "cr3"),
            (6, "wrmsr"),
            (8, "vmwrite"),
            (11, "out"),
            (13, "invlpg"),
            (14, "lgdt"),
        ]
    );
    assert_eq!(
        found.uses,
        [Reference {
            line: 8,
            name: "vmwrite",
            assembly: true
        }]
    );
    assert_eq!(
        found.unread,
        [
            (22, "fn $name".to_owned()),
            (23, "export_name = $symbol".to_owned()),
            (28, ".include".to_owned()),
            (30, "h\\()lt".to_owned()),
            (34, ".mri".to_owned())
        ]
    );
}

#[test]
fn quotes_names_and_built_directives_paste_too() {
    // LLVM drops quotes inside a macro's argument, an argument's name may hold `.`, and `.irp` or a
    // separator can put a directive's name together; quotes around a word paste nothing.
    let source = r#"
global_asm!(
    "m h\"lt\", wr\"\"msr, a=s\"ti\"",
    ".macro m a.b",
    "cr\\a.b",
    "h\\(x)lt",
    ".endm",
    ".irp d, altmacro",
    ".alt\\()macro",
    ".endr",
    ".irp d, include, INCBIN",
    ".\\d \"payload.inc\"",
    ".endr",
    ".inc\\()lude \"payload.inc\"",
    ".pushsection .note, \"a\"",
    ".asciz \"a message\"",
);
"#;
    let expected = [
        (3, "h\"lt"),
        (3, "wr\"\"msr"),
        (3, "s\"ti"),
        (5, "cr\\a.b"),
        (6, "h\\(x)lt"),
        (8, ".altmacro"),
        (9, "alt\\()macro"),
        (11, "include"),
        (11, "incbin"),
        (14, "inc\\()lude"),
    ];
    let expected: Vec<_> = (expected.into_iter())
        .map(|(line, what)| (line, what.to_owned()))
        .collect();
    assert_eq!(unread(source), expected);
    // In an assembly file, `&name&` is an argument under `.mri`, and the C preprocessor splices a
    // line that ends with a backslash to the next.
    let file = ".mri 1\n    h&a&lt\n    wr\\\nmsr\n";
    let expected = [(1, ".mri"), (2, "h&a&lt"), (3, "\\ at the end of a line")];
    let expected: Vec<_> = (expected.into_iter())
        .map(|(line, what)| (line, what.to_owned()))
        .collect();
    assert_eq!(assembly(file).unread, expected);
}

#[test]
fn macros_and_inner_attributes_cannot_hide_symbols() {
    // An unmangled symbol's name is read wherever it's written, and what could unmangle a name or
    // declare an extern block's item where the scan can't read it is unread; forwarding a struct's
    // attributes is neither.
    let source = r#"
fn hlt() {
    #![unsafe(no_mangle)]
}
fn invalidate() {
    #![unsafe(export_name = "invd")]
}
attribute!(unsafe(export_name = "wrmsr"));
tramp!(#[unsafe(no_mangle)] fn handler => hlt);
block!(extern "C" {} { safe fn clts(); });
unsafe extern "C" {
    foreign! { safe fn port(); }
}
macro_rules! items {
    ($abi:literal, $vis:vis, $name:ident, $item:item, $body:tt) => {
        unsafe extern "C" { fn lgdt(); $item }
        unsafe extern $abi { safe fn cli(); }
        unsafe extern "C" $body
        #[unsafe(no_mangle)]
        $vis unsafe fn $name() {}
        #[unsafe(no_mangle)]
        $item
        $(#[$doc])*
        #[derive(Clone)]
        pub struct $name;
    };
}
"#;
    let found = references(source, true).expect("the source tokenizes");
    assert_eq!(found.privileged, [(6, "invd"), (8, "wrmsr"), (16, "lgdt")]);
    let expected = [
        (3, "#![no_mangle]"),
        (9, "no_mangle"),
        (10, "extern \"C\""),
        (12, "foreign! in an extern block"),
        (16, "$ in an extern block"),
        (17, "extern $ abi"),
        (18, "extern \"C\" $"),
        (19, "#[no_mangle] $"),
        (21, "#[no_mangle] $"),
    ];
    let expected: Vec<_> = (expected.into_iter())
        .map(|(line, what)| (line, what.to_owned()))
        .collect();
    assert_eq!(found.unread, expected);
}

#[test]
fn string_literals_resolve_their_escapes() {
    assert_eq!(
        string(r#""vmresume\nvmlaunch""#).as_deref(),
        Some("vmresume\nvmlaunch")
    );
    assert_eq!(
        string(r#""\x76mwrite \u{76}mlaunch""#).as_deref(),
        Some("vmwrite vmlaunch")
    );
    assert_eq!(string(r#""\u{0_076}mresume""#).as_deref(), Some("vmresume"));
    assert_eq!(string("\"vm\\\n    write\"").as_deref(), Some("vmwrite"));
    assert_eq!(
        string(r###"br#"vmwrite "x""#"###).as_deref(),
        Some(r#"vmwrite "x""#)
    );
    assert_eq!(string("'v'"), None);
    assert_eq!(string("0x0f"), None);
}
