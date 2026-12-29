//! Splits the source into words.

use super::{Res, err};

#[derive(Clone, Debug, PartialEq)]
pub enum Token {
    Name(String),
    Int(i128, Option<String>),
    /// As it is written, without underscores.
    Float(String, Option<String>),
    Bytes(Vec<u8>),
    /// An operator or bracket.
    Sign(&'static str),
    End,
}

/// Longer ones first.
const SIGNS: [&str; 51] = [
    "==>", "<<=", ">>=", "...", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "++", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", ">>", "..", "+", "-", "*", "/", "%", "&", "|", "^", "!", "=",
    "<", ">", "(", ")", "[", "]", "{", "}", ",", ";", ":", ".", "#", "?", "@", "'",
];

pub fn lex(text: &str) -> Res<Vec<(u32, Token)>> {
    let bytes = text.as_bytes();
    let (mut out, mut i, mut line) = (vec![], 0, 1);
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
        } else if b.is_ascii_whitespace() {
            i += 1;
        } else if text[i..].starts_with("//") {
            i += text[i..].find('\n').unwrap_or(text.len() - i);
        } else if b == b'"' {
            let start = line;
            let mut s = vec![];
            i += 1;
            loop {
                let Some(&c) = bytes.get(i) else { return err(start, "this text has no closing quote") };
                i += 1;
                match c {
                    b'"' => break,
                    b'\\' => {
                        s.push(escaped(bytes.get(i)).map_or_else(|| err(line, "unknown escape in text"), Ok)?);
                        i += 1;
                    }
                    c => {
                        line += u32::from(c == b'\n');
                        s.push(c);
                    }
                }
            }
            out.push((start, Token::Bytes(s)));
        } else if text[i..].starts_with("b'") {
            // One byte, as a number.
            let (c, end) = match bytes.get(i + 2) {
                Some(b'\\') => (escaped(bytes.get(i + 3)), i + 4),
                c => (c.copied().filter(|c| *c != b'\'' && (b' '..=b'~').contains(c)), i + 3),
            };
            let (Some(c), Some(b'\'')) = (c, bytes.get(end)) else { return err(line, "this is not a single byte") };
            i = end + 1;
            out.push((line, Token::Int(i128::from(c), Some("u8".into()))));
        } else if b.is_ascii_digit() {
            let is_field = matches!(out.last(), Some((_, Token::Sign("."))));
            let mut word: String = bytes[i..].iter().take_while(|b| is_word(**b)).map(|b| *b as char).collect();
            // A point only belongs to a number with a digit behind it.
            let rest = &bytes[i + word.len()..];
            if !is_field && rest.first() == Some(&b'.') && rest.get(1).is_some_and(u8::is_ascii_digit) {
                word.push('.');
                word.extend(rest[1..].iter().take_while(|b| is_word(**b)).map(|b| *b as char));
            }
            if let (Some('e' | 'E'), Some(s @ (b'-' | b'+'))) = (word.chars().last(), bytes.get(i + word.len())) && !word.starts_with("0x") {
                word.push(*s as char);
                let from = i + word.len();
                word.extend(bytes[from..].iter().take_while(|b| is_word(**b)).map(|b| *b as char));
            }
            i += word.len();
            out.push((line, number(&word).map_or_else(|| err(line, format!("{word} is not a number")), Ok)?));
        } else if is_word(b) {
            let word: String = bytes[i..].iter().take_while(|b| is_word(**b)).map(|b| *b as char).collect();
            i += word.len();
            out.push((line, Token::Name(word)));
        } else if let Some(s) = SIGNS.iter().find(|s| text.is_char_boundary(i) && text[i..].starts_with(**s)) {
            i += s.len();
            out.push((line, Token::Sign(s)));
        } else {
            return err(line, format!("unexpected character {:?}", text[i..].chars().next().unwrap_or('?')));
        }
    }
    out.push((line, Token::End));
    Ok(out)
}

/// The byte that is written with a `\` before this.
fn escaped(c: Option<&u8>) -> Option<u8> {
    Some(match c? {
        b'n' => b'\n',
        b't' => b'\t',
        b'0' => 0,
        c @ (b'\\' | b'"' | b'\'') => *c,
        _ => return None,
    })
}
fn number(word: &str) -> Option<Token> {
    // What comes behind the first digits. Those of `0x1f` end at the `x`.
    let rest = word.trim_start_matches(|c: char| c.is_ascii_digit() || c == '_');
    if rest.starts_with(['.', 'e', 'E', 'f']) {
        let (digits, ty) = match word.find('f') {
            Some(at) => (&word[..at], Some(word[at..].to_string())),
            None => (word, None),
        };
        let digits = digits.replace('_', "");
        let fine = digits.parse::<f64>().is_ok() && ty.as_deref().is_none_or(|t| t == "f32" || t == "f64");
        return fine.then_some(Token::Float(digits, ty));
    }
    let (word, ty) = match word.find(['u', 'i']) {
        Some(at) => (&word[..at], Some(word[at..].to_string())),
        None => (word, None),
    };
    let digits = word.replace('_', "");
    let n = if let Some(hex) = digits.strip_prefix("0x") {
        i128::from_str_radix(hex, 16)
    } else if let Some(bits) = digits.strip_prefix("0b") {
        i128::from_str_radix(bits, 2)
    } else {
        digits.parse()
    };
    Some(Token::Int(n.ok()?, ty))
}
