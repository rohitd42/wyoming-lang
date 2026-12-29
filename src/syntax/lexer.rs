//! Splits the source into words.

use super::{Res, err};

#[derive(Clone, Debug, PartialEq)]
pub enum Token {
    Name(String),
    Int(i128, Option<String>),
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
                        s.push(match bytes.get(i) {
                            Some(b'n') => b'\n',
                            Some(b't') => b'\t',
                            Some(b'0') => 0,
                            Some(c @ (b'\\' | b'"')) => *c,
                            _ => return err(line, "unknown escape in text"),
                        });
                        i += 1;
                    }
                    c => {
                        line += u32::from(c == b'\n');
                        s.push(c);
                    }
                }
            }
            out.push((start, Token::Bytes(s)));
        } else if b.is_ascii_digit() {
            let word: String = bytes[i..].iter().take_while(|b| is_word(**b)).map(|b| *b as char).collect();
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

fn number(word: &str) -> Option<Token> {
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
