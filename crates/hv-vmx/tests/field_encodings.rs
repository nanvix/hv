// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bit fields of the VMCS field encodings in `vmcs::field` (SDM Vol. 3C §27.11.2): full access in
//! bit 0, the index in bits 9:1, the type in bits 11:10, the width in bits 14:13, and the reserved
//! bits 12 and 31:15 clear. The table here gives each field's width, type, and index from SDM Vol. 3D
//! Appendix B a second time, apart from `vmcs::field`, so that a typo in either one shows. That both
//! match the SDM is one of T8's review facts (docs/verification.md, "VM-entry review facts"). A
//! field that `vmcs::field` gains goes in the table too: a test reads the module's source and fails
//! on a constant without a row, and a row that names no constant doesn't compile.

use hv_intrinsics::vmx::is_writable;
use hv_vmx::vmcs::field;
use std::collections::BTreeSet;

/// The source of `vmcs::field`.
const FIELD_SOURCE: &str = include_str!("../src/vmcs/field.rs");

/// A field's width, bits 14:13 of its encoding.
#[derive(Clone, Copy, Debug)]
enum Width {
    Bits16 = 0,
    Bits64 = 1,
    Bits32 = 2,
    Natural = 3,
}

/// A field's type, bits 11:10 of its encoding.
#[derive(Clone, Copy, Debug)]
enum Type {
    Control = 0,
    ExitInfo = 1,
    Guest = 2,
    Host = 3,
}

/// A row of [`FIELDS`]: the constant's name and value, and its field's width, type, and index.
macro_rules! row {
    ($name:ident, $width:ident, $kind:ident, $index:expr) => {
        (
            stringify!($name),
            field::$name,
            Width::$width,
            Type::$kind,
            $index,
        )
    };
}

/// Each constant of `vmcs::field`, in Appendix B's order.
const FIELDS: [(&str, u32, Width, Type, u32); 88] = [
    // B.1: 16-bit fields.
    row!(VPID, Bits16, Control, 0),
    row!(GUEST_ES_SELECTOR, Bits16, Guest, 0),
    row!(HOST_ES_SELECTOR, Bits16, Host, 0),
    row!(HOST_CS_SELECTOR, Bits16, Host, 1),
    row!(HOST_SS_SELECTOR, Bits16, Host, 2),
    row!(HOST_DS_SELECTOR, Bits16, Host, 3),
    row!(HOST_FS_SELECTOR, Bits16, Host, 4),
    row!(HOST_GS_SELECTOR, Bits16, Host, 5),
    row!(HOST_TR_SELECTOR, Bits16, Host, 6),
    // B.2: 64-bit fields.
    row!(IO_BITMAP_A, Bits64, Control, 0),
    row!(IO_BITMAP_B, Bits64, Control, 1),
    row!(MSR_BITMAP, Bits64, Control, 2),
    row!(TSC_OFFSET, Bits64, Control, 8),
    row!(EPT_POINTER, Bits64, Control, 13),
    row!(XSS_EXIT_BITMAP, Bits64, Control, 22),
    row!(TSC_MULTIPLIER, Bits64, Control, 25),
    row!(GUEST_PHYSICAL_ADDRESS, Bits64, ExitInfo, 0),
    row!(LINK_POINTER, Bits64, Guest, 0),
    row!(GUEST_DEBUGCTL, Bits64, Guest, 1),
    row!(GUEST_PAT, Bits64, Guest, 2),
    row!(GUEST_EFER, Bits64, Guest, 3),
    row!(GUEST_PDPTE0, Bits64, Guest, 5),
    row!(GUEST_PDPTE1, Bits64, Guest, 6),
    row!(GUEST_PDPTE2, Bits64, Guest, 7),
    row!(GUEST_PDPTE3, Bits64, Guest, 8),
    row!(HOST_PAT, Bits64, Host, 0),
    row!(HOST_EFER, Bits64, Host, 1),
    // B.3: 32-bit fields.
    row!(PIN_CONTROLS, Bits32, Control, 0),
    row!(PROC_CONTROLS, Bits32, Control, 1),
    row!(EXCEPTION_BITMAP, Bits32, Control, 2),
    row!(PF_ERROR_CODE_MASK, Bits32, Control, 3),
    row!(PF_ERROR_CODE_MATCH, Bits32, Control, 4),
    row!(CR3_TARGET_COUNT, Bits32, Control, 5),
    row!(EXIT_CONTROLS, Bits32, Control, 6),
    row!(EXIT_MSR_STORE_COUNT, Bits32, Control, 7),
    row!(EXIT_MSR_LOAD_COUNT, Bits32, Control, 8),
    row!(ENTRY_CONTROLS, Bits32, Control, 9),
    row!(ENTRY_MSR_LOAD_COUNT, Bits32, Control, 10),
    row!(ENTRY_INTERRUPTION_INFO, Bits32, Control, 11),
    row!(ENTRY_EXCEPTION_ERROR_CODE, Bits32, Control, 12),
    row!(ENTRY_INSTRUCTION_LENGTH, Bits32, Control, 13),
    row!(PROC_CONTROLS2, Bits32, Control, 15),
    row!(INSTRUCTION_ERROR, Bits32, ExitInfo, 0),
    row!(EXIT_REASON, Bits32, ExitInfo, 1),
    row!(EXIT_INTERRUPTION_INFO, Bits32, ExitInfo, 2),
    row!(EXIT_INTERRUPTION_ERROR_CODE, Bits32, ExitInfo, 3),
    row!(IDT_VECTORING_INFO, Bits32, ExitInfo, 4),
    row!(IDT_VECTORING_ERROR_CODE, Bits32, ExitInfo, 5),
    row!(EXIT_INSTRUCTION_LENGTH, Bits32, ExitInfo, 6),
    row!(EXIT_INSTRUCTION_INFO, Bits32, ExitInfo, 7),
    row!(GUEST_ES_LIMIT, Bits32, Guest, 0),
    row!(GUEST_GDTR_LIMIT, Bits32, Guest, 8),
    row!(GUEST_IDTR_LIMIT, Bits32, Guest, 9),
    row!(GUEST_ES_ACCESS_RIGHTS, Bits32, Guest, 10),
    row!(GUEST_INTERRUPTIBILITY, Bits32, Guest, 18),
    row!(GUEST_ACTIVITY, Bits32, Guest, 19),
    row!(GUEST_SYSENTER_CS, Bits32, Guest, 21),
    row!(HOST_SYSENTER_CS, Bits32, Host, 0),
    // B.4: natural-width fields.
    row!(CR0_GUEST_HOST_MASK, Natural, Control, 0),
    row!(CR4_GUEST_HOST_MASK, Natural, Control, 1),
    row!(CR0_READ_SHADOW, Natural, Control, 2),
    row!(CR4_READ_SHADOW, Natural, Control, 3),
    row!(EXIT_QUALIFICATION, Natural, ExitInfo, 0),
    row!(GUEST_LINEAR_ADDRESS, Natural, ExitInfo, 5),
    row!(GUEST_CR0, Natural, Guest, 0),
    row!(GUEST_CR3, Natural, Guest, 1),
    row!(GUEST_CR4, Natural, Guest, 2),
    row!(GUEST_ES_BASE, Natural, Guest, 3),
    row!(GUEST_GDTR_BASE, Natural, Guest, 11),
    row!(GUEST_IDTR_BASE, Natural, Guest, 12),
    row!(GUEST_DR7, Natural, Guest, 13),
    row!(GUEST_RSP, Natural, Guest, 14),
    row!(GUEST_RIP, Natural, Guest, 15),
    row!(GUEST_RFLAGS, Natural, Guest, 16),
    row!(GUEST_PENDING_DEBUG, Natural, Guest, 17),
    row!(GUEST_SYSENTER_ESP, Natural, Guest, 18),
    row!(GUEST_SYSENTER_EIP, Natural, Guest, 19),
    row!(HOST_CR0, Natural, Host, 0),
    row!(HOST_CR3, Natural, Host, 1),
    row!(HOST_CR4, Natural, Host, 2),
    row!(HOST_FS_BASE, Natural, Host, 3),
    row!(HOST_GS_BASE, Natural, Host, 4),
    row!(HOST_TR_BASE, Natural, Host, 5),
    row!(HOST_GDTR_BASE, Natural, Host, 6),
    row!(HOST_IDTR_BASE, Natural, Host, 7),
    row!(HOST_SYSENTER_ESP, Natural, Host, 8),
    row!(HOST_SYSENTER_EIP, Natural, Host, 9),
    row!(HOST_RIP, Natural, Host, 11),
];

/// The parts of `encoding`: its access type (0 for full), index, type, and width, and its reserved
/// bits.
fn decode(encoding: u32) -> (u32, u32, u32, u32, u32) {
    let (access, index) = (encoding & 1, (encoding >> 1) & 0x1ff);
    let (kind, width) = ((encoding >> 10) & 3, (encoding >> 13) & 3);
    (access, index, kind, width, encoding & !0x6fff)
}

#[test]
fn each_encoding_holds_its_fields_width_type_and_index() {
    for (name, encoding, width, kind, index) in FIELDS {
        assert_eq!(
            decode(encoding),
            (0, index, kind as u32, width as u32, 0),
            "{name} ({encoding:#06x}): access type, index, type, width, and reserved bits"
        );
    }
}

/// A guest segment register's fields are at `GUEST_ES_*` plus twice the register's index: ES, CS,
/// SS, DS, FS, GS, LDTR, then TR. Each lands on the field of the same width and type with the next
/// index, which no other constant uses.
#[test]
fn a_segment_registers_fields_follow_es_by_twice_its_index() {
    // Appendix B's encodings of TR's fields, the last register's.
    let tr = 7;
    assert_eq!(field::GUEST_ES_SELECTOR + 2 * tr, 0x080e);
    assert_eq!(field::GUEST_ES_LIMIT + 2 * tr, 0x480e);
    assert_eq!(field::GUEST_ES_ACCESS_RIGHTS + 2 * tr, 0x4822);
    assert_eq!(field::GUEST_ES_BASE + 2 * tr, 0x6814);
    let es_fields = [
        field::GUEST_ES_SELECTOR,
        field::GUEST_ES_LIMIT,
        field::GUEST_ES_ACCESS_RIGHTS,
        field::GUEST_ES_BASE,
    ];
    for es in es_fields {
        let (access, index, kind, width, reserved) = decode(es);
        for register in 1..=tr {
            let encoding = es + 2 * register;
            assert_eq!(
                decode(encoding),
                (access, index + register, kind, width, reserved)
            );
            let other = FIELDS.iter().find(|row| row.1 == encoding);
            assert!(other.is_none(), "{encoding:#06x} is {other:?}'s encoding");
        }
    }
}

#[test]
fn no_two_constants_share_an_encoding() {
    for (i, (name, encoding, ..)) in FIELDS.iter().enumerate() {
        let other = FIELDS[..i].iter().find(|row| row.1 == *encoding);
        assert!(other.is_none(), "{name} has {other:?}'s encoding");
    }
}

/// The largest value that a field of width `width` holds.
fn widest(width: Width) -> u64 {
    match width {
        Width::Bits16 => 0xffff,
        Width::Bits32 => 0xffff_ffff,
        Width::Bits64 | Width::Natural => u64::MAX,
    }
}

/// hv-intrinsics' model of VMWRITE (`vmx::writable`) takes a write of any value that fits a field,
/// at the field's encoding, and refuses one that VMWRITE would truncate or write in part: a value
/// one bit wider than a 16- or 32-bit field, or the high half of a 64-bit field.
#[test]
fn the_vmcs_model_takes_whole_writes_that_fit_and_no_others() {
    for (name, encoding, width, ..) in FIELDS {
        assert!(
            is_writable(encoding, widest(width)),
            "{name}: its widest value"
        );
        match width {
            Width::Bits16 | Width::Bits32 => {
                assert!(
                    !is_writable(encoding, widest(width) + 1),
                    "{name}: one bit too wide"
                );
            }
            Width::Bits64 => assert!(!is_writable(encoding + 1, 0), "{name}: its high half"),
            Width::Natural => {}
        }
    }
}

/// The length of the string, raw string, or character literal at the start of `rest`, if one is
/// there, with an optional `b` or `c` prefix.
fn literal_len(rest: &str) -> Option<usize> {
    let body = rest.strip_prefix(['b', 'c']).unwrap_or(rest);
    let start = rest.len() - body.len();
    if let Some(raw) = body.strip_prefix('r') {
        let hashes = raw.len() - raw.trim_start_matches('#').len();
        let quoted = raw[hashes..].strip_prefix('"')?;
        let close = format!("\"{}", "#".repeat(hashes));
        let end = quoted
            .find(&close)
            .map_or(quoted.len(), |i| i + close.len());
        return Some(rest.len() - quoted.len() + end);
    }
    if let Some(quoted) = body.strip_prefix('"') {
        let mut chars = quoted.char_indices();
        while let Some((i, c)) = chars.next() {
            match c {
                '\\' => _ = chars.next(),
                '"' => return Some(start + 1 + i + 1),
                _ => {}
            }
        }
        return Some(rest.len());
    }
    let quoted = body.strip_prefix('\'')?;
    let mut chars = quoted.char_indices();
    let (_, first) = chars.next()?;
    let end = if first == '\\' {
        2 + quoted.get(2..)?.find('\'')?
    } else {
        // A lifetime, unless a quote closes the character.
        let (i, next) = chars.next()?;
        (next == '\'').then_some(i)?
    };
    Some(start + 1 + end + 1)
}

/// The tokens of Rust `source`, as identifiers, numbers, and single punctuation characters, with
/// comments, doc comments included, and string and character literals left out.
fn tokens(source: &str) -> Vec<&str> {
    let mut tokens = Vec::new();
    let mut rest = source;
    while let Some(c) = rest.chars().next() {
        if rest.starts_with("//") {
            rest = &rest[rest.find('\n').unwrap_or(rest.len())..];
        } else if rest.starts_with("/*") {
            let mut depth = 0;
            while !rest.is_empty() {
                if rest.starts_with("/*") {
                    depth += 1;
                    rest = &rest[2..];
                } else if rest.starts_with("*/") {
                    depth -= 1;
                    rest = &rest[2..];
                    if depth == 0 {
                        break;
                    }
                } else {
                    rest = &rest[rest.chars().next().map_or(0, char::len_utf8)..];
                }
            }
        } else if let Some(len) = literal_len(rest) {
            rest = &rest[len..];
        } else if c.is_alphanumeric() || c == '_' {
            let end = rest
                .find(|c: char| !(c.is_alphanumeric() || c == '_'))
                .unwrap_or(rest.len());
            tokens.push(&rest[..end]);
            rest = &rest[end..];
        } else {
            if !c.is_whitespace() {
                tokens.push(&rest[..c.len_utf8()]);
            }
            rest = &rest[c.len_utf8()..];
        }
    }
    tokens
}

/// The names of the public constants that Rust `source` declares: `pub const NAME:`, with Verus's
/// `exec` mode allowed before `const`, and with any comments, attributes, and line breaks around.
fn public_constants(source: &str) -> BTreeSet<&str> {
    let tokens = tokens(source);
    let mut names = BTreeSet::new();
    for (i, window) in tokens.windows(3).enumerate() {
        if let ["const", name, ":"] = window {
            let before = tokens[..i].iter().rev().find(|t| **t != "exec");
            if before == Some(&"pub") {
                names.insert(*name);
            }
        }
    }
    names
}

#[test]
fn public_constants_skips_comments_literals_and_private_items() {
    let source = r##"
        //! pub const IN_A_DOC_COMMENT: u32 = 0;
        /// A doc comment.
        #[allow(dead_code)]
        pub const
            WRAPPED
            : u32 = 0x0800;
        pub exec const EXEC: u32 = 0x0802;
        /* pub const IN_A /* nested */ BLOCK_COMMENT: u32 = 0; */
        #[doc = "pub const IN_A_STRING: u32 = 0;"]
        #[doc = r#"A "raw string, then pub const IN_A_RAW_STRING: u32 = 0;"#]
        pub const AFTER_A_RAW_STRING: u32 = 0x0806;
        const QUOTE: char = '"';
        const ESCAPED: [u8; 2] = [b'\'', b'\\'];
        pub const AFTER_CHARACTERS: u32 = 0x0808;
        fn lifetime<'a>(field: &'a u32) -> &'a u32 { field }
        pub(crate) const RESTRICTED: u32 = 0;
        const PRIVATE: u32 = 0;
        pub const fn function() -> u32 { 0 }
        pub const LAST: u32 = 0x0804;
    "##;
    let expected = BTreeSet::from([
        "AFTER_A_RAW_STRING",
        "AFTER_CHARACTERS",
        "EXEC",
        "LAST",
        "WRAPPED",
    ]);
    assert_eq!(public_constants(source), expected);
}

#[test]
fn each_constant_has_a_row() {
    let constants = public_constants(FIELD_SOURCE);
    let rows: BTreeSet<&str> = FIELDS.iter().map(|row| row.0).collect();
    let missing: Vec<_> = constants.difference(&rows).collect();
    assert!(
        missing.is_empty(),
        "vmcs::field's {missing:?} have no row in FIELDS: add each one's width, type, and index from \
         SDM Vol. 3D Appendix B"
    );
    let unread: Vec<_> = rows.difference(&constants).collect();
    assert!(
        unread.is_empty(),
        "public_constants doesn't find {unread:?} in vmcs::field's source"
    );
}
