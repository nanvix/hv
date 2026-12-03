//! The subset of TOML that `hv.toml` uses: comments, `[table]` headers, and `key = value` pairs
//! with bare keys, one per line. A value is a basic string (`"..."`, with TOML's escapes), a literal
//! string (`'...'`), a decimal integer, or a boolean (`true` or `false`). Strings can't contain
//! control characters other than tab, escaped or not.

use alloc::string::String;

/// A line of a TOML file.
#[derive(Debug, PartialEq, Eq)]
pub enum Line<'a> {
    /// A blank line or a comment.
    Empty,
    /// `[name]`
    Table(&'a str),
    /// `key = value`
    Pair(&'a str, Value),
}

#[derive(Debug, PartialEq, Eq)]
pub enum Value {
    String(String),
    Integer(u64),
    Boolean(bool),
}

/// Parses a line; an error says what's wrong with it.
pub fn parse_line(line: &str) -> Result<Line<'_>, &'static str> {
    let mut cursor = Cursor(line);
    cursor.skip_whitespace();
    let parsed = if cursor.at_end() {
        Line::Empty
    } else if cursor.eat('[') {
        cursor.skip_whitespace();
        let name = cursor.bare_key()?;
        cursor.skip_whitespace();
        cursor.expect(']', "expected `]`")?;
        Line::Table(name)
    } else {
        let key = cursor.bare_key()?;
        cursor.skip_whitespace();
        cursor.expect('=', "expected `=`")?;
        cursor.skip_whitespace();
        Line::Pair(key, cursor.value()?)
    };
    cursor.skip_whitespace();
    if !cursor.at_end() {
        return Err("unexpected text at the end of the line");
    }
    Ok(parsed)
}

/// The unparsed rest of a line.
struct Cursor<'a>(&'a str);

impl<'a> Cursor<'a> {
    fn skip_whitespace(&mut self) {
        self.0 = self.0.trim_start_matches([' ', '\t']);
    }

    fn at_end(&self) -> bool {
        self.0.is_empty() || self.0.starts_with('#')
    }

    fn eat(&mut self, c: char) -> bool {
        self.0.strip_prefix(c).map(|rest| self.0 = rest).is_some()
    }

    fn expect(&mut self, c: char, error: &'static str) -> Result<(), &'static str> {
        if self.eat(c) { Ok(()) } else { Err(error) }
    }

    fn take_while(&mut self, accept: impl Fn(char) -> bool) -> &'a str {
        let end = self.0.find(|c| !accept(c)).unwrap_or(self.0.len());
        let (taken, rest) = self.0.split_at(end);
        self.0 = rest;
        taken
    }

    fn bare_key(&mut self) -> Result<&'a str, &'static str> {
        match self.take_while(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-') {
            "" => Err("expected a key"),
            key => Ok(key),
        }
    }

    fn value(&mut self) -> Result<Value, &'static str> {
        if self.0.starts_with("\"\"\"") || self.0.starts_with("'''") {
            Err("multi-line strings aren't supported")
        } else if self.eat('"') {
            self.basic_string().map(Value::String)
        } else if self.eat('\'') {
            let text = self.take_while(|c| c != '\'');
            self.expect('\'', "unterminated string")?;
            checked(text.into()).map(Value::String)
        } else if self.0.starts_with(|c: char| c.is_ascii_digit()) {
            self.integer().map(Value::Integer)
        } else {
            match self.take_while(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-') {
                "true" => Ok(Value::Boolean(true)),
                "false" => Ok(Value::Boolean(false)),
                _ => Err("expected a string, an integer, or a boolean"),
            }
        }
    }

    fn basic_string(&mut self) -> Result<String, &'static str> {
        let mut chars = self.0.chars();
        let mut string = String::new();
        loop {
            match chars.next().ok_or("unterminated string")? {
                '"' => break,
                '\\' => string.push(escape(&mut chars)?),
                c => string.push(c),
            }
        }
        self.0 = chars.as_str();
        checked(string)
    }

    fn integer(&mut self) -> Result<u64, &'static str> {
        let digits = self.take_while(|c| c.is_ascii_digit() || c == '_');
        let leading_zero = digits.len() > 1 && digits.starts_with('0');
        if leading_zero || digits.ends_with('_') || digits.contains("__") {
            return Err("invalid integer");
        }
        let mut value = 0u64;
        for digit in digits.bytes().filter(|&b| b != b'_') {
            let next = value
                .checked_mul(10)
                .and_then(|v| v.checked_add(u64::from(digit - b'0')));
            value = next.ok_or("integer too large")?;
        }
        Ok(value)
    }
}

/// Decodes the escape sequence after a `\`.
fn escape(chars: &mut core::str::Chars<'_>) -> Result<char, &'static str> {
    let digits = match chars.next() {
        Some('b') => return Ok('\u{8}'),
        Some('t') => return Ok('\t'),
        Some('n') => return Ok('\n'),
        Some('f') => return Ok('\u{c}'),
        Some('r') => return Ok('\r'),
        Some(c @ ('"' | '\\')) => return Ok(c),
        Some('u') => 4,
        Some('U') => 8,
        _ => return Err("invalid escape sequence"),
    };
    let rest = chars.as_str();
    let hex = rest
        .get(..digits)
        .filter(|hex| hex.bytes().all(|b| b.is_ascii_hexdigit()));
    let code = hex.and_then(|hex| u32::from_str_radix(hex, 16).ok());
    *chars = rest[hex.map_or(0, str::len)..].chars();
    code.and_then(char::from_u32)
        .ok_or("invalid escape sequence")
}

/// Rejects the control characters that the subset forbids.
fn checked(string: String) -> Result<String, &'static str> {
    if string.chars().any(|c| c.is_ascii_control() && c != '\t') {
        return Err("control character in a string");
    }
    Ok(string)
}

#[cfg(test)]
mod tests;
