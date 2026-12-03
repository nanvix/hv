use super::*;

fn pair(key: &str, value: Value) -> Result<Line<'_>, &'static str> {
    Ok(Line::Pair(key, value))
}

fn string(text: &str) -> Value {
    Value::String(text.into())
}

#[test]
fn parses_lines() {
    let cases = [
        ("", Ok(Line::Empty)),
        ("  # a comment", Ok(Line::Empty)),
        ("[hv]", Ok(Line::Table("hv"))),
        (" [ root ]  # comment", Ok(Line::Table("root"))),
        (r"path = '\EFI\hv'", pair("path", string(r"\EFI\hv"))),
        ("s=\"a # b\"\t# c", pair("s", string("a # b"))),
        ("n = 1_024", pair("n", Value::Integer(1024))),
        (
            "n = 18446744073709551615",
            pair("n", Value::Integer(u64::MAX)),
        ),
        ("n = 0", pair("n", Value::Integer(0))),
        ("b = true", pair("b", Value::Boolean(true))),
        ("b = false  # comment", pair("b", Value::Boolean(false))),
    ];
    for (line, expected) in cases {
        assert_eq!(parse_line(line), expected, "{line}");
    }
}

#[test]
fn unescapes_basic_strings() {
    let line = concat!(r#"s = "\\EFI \"q\""#, "\t", r#"\t \u00e9 \U0001F600""#);
    let expected = string("\\EFI \"q\"\t\t \u{e9} \u{1F600}");
    assert_eq!(parse_line(line), pair("s", expected));
}

#[test]
fn rejects_malformed_lines() {
    let cases = [
        ("image", "expected `=`"),
        ("= 1", "expected a key"),
        ("[hv", "expected `]`"),
        ("[[hv]]", "expected a key"),
        ("a.b = 1", "expected `=`"),
        ("[hv] x", "unexpected text at the end of the line"),
        ("a = 1 2", "unexpected text at the end of the line"),
        ("a = True", "expected a string, an integer, or a boolean"),
        ("a = truex", "expected a string, an integer, or a boolean"),
        ("a = -1", "expected a string, an integer, or a boolean"),
        ("a = [1]", "expected a string, an integer, or a boolean"),
        ("a = \"\"\"x\"\"\"", "multi-line strings aren't supported"),
        ("a = '''x'''", "multi-line strings aren't supported"),
        ("a = \"open", "unterminated string"),
        ("a = 'open", "unterminated string"),
        (r#"a = "\q""#, "invalid escape sequence"),
        (r#"a = "\u12""#, "invalid escape sequence"),
        (r#"a = "\u+123""#, "invalid escape sequence"),
        (r#"a = "\uD800""#, "invalid escape sequence"),
        (r#"a = "\u0000""#, "control character in a string"),
        (r#"a = "\n""#, "control character in a string"),
        ("a = 'x\u{1}'", "control character in a string"),
        ("a = 0256", "invalid integer"),
        ("a = 1__0", "invalid integer"),
        ("a = 10_", "invalid integer"),
        ("a = 18446744073709551616", "integer too large"),
    ];
    for (line, error) in cases {
        assert_eq!(parse_line(line), Err(error), "{line}");
    }
}
