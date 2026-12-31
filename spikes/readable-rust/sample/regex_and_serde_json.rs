use crates_rust::{Counts, is_match, owned, parse, point, same};
use regex::Regex;
use serde_json::Value;

fn check(ok: bool) {
    if !ok {
        std::process::abort()
    }
}

fn regex(pattern: &str) -> Regex {
    match Regex::new(pattern) {
        Ok(r) => r,
        Err(_) => std::process::abort(),
    }
}

/// The matches borrow from both the pattern and the text.
fn digits<'r, 'h>(re: &'r Regex, text: &'h str) -> usize {
    let mut found = re.find_iter(text);
    let mut n = 0usize;
    loop {
        match found.next() {
            None => break,
            Some(m) => {
                n = n.wrapping_add(m.as_str().len());
            }
        }
    }
    n
}

fn count_words<'h>(text: &'h str, counts: &mut Counts) {
    let re = regex("[a-z]+");
    {
        let r = &re;
        let mut found = r.find_iter(text);
        loop {
            match found.next() {
                None => break,
                Some(m) => {
                    let word = owned(m.as_str());
                    let n = match counts.get(word.as_str()).copied() {
                        Some(n) => n,
                        None => 0u32,
                    };
                    let _ = counts.insert(word, n.wrapping_add(1));
                }
            }
        }
    }
}

/// no `Deadlock` and no `Spawn`
fn matches(re: &Regex, text: &str) -> bool {
    is_match(re, text)
}

fn run() -> u32 {
    // regex
    let re = regex("[0-9]+");
    check(re.is_match("abc 12") && !re.is_match("abc"));
    check(matches(&re, "abc 12") && !matches(&re, "abc"));
    match Regex::new("(") {
        Ok(_) => std::process::abort(),
        Err(e) => check(e.to_string().len() > 10),
    }
    {
        let (r, h) = (&re, "a1 b22 c333");
        check(digits(r, h) == 6);
        match r.find(h) {
            Some(m) => check(m.start() == 1 && m.end() == 2),
            None => std::process::abort(),
        }
        let out = r.replace_all(h, "#");
        check(same(&out, "a# b# c#"));
    }
    // serde_json
    let value = match parse("{\"name\": \"Ada\", \"born\": 1815, \"tags\": [true, 2.5]}") {
        Ok(v) => v,
        Err(_) => std::process::abort(),
    };
    {
        let v = &value;
        match serde_name(v) {
            Some(n) => check(same(n, "Ada")),
            None => std::process::abort(),
        }
        match v.get("born") {
            Some(born) => check(born.as_i64() == Some(1815)),
            None => std::process::abort(),
        }
        match v.get("tags") {
            Some(tags) => match tags.get(1usize) {
                Some(x) => match x.as_f64() {
                    Some(f) => check(f.to_bits() == 2.5f64.to_bits()),
                    None => std::process::abort(),
                },
                None => std::process::abort(),
            },
            None => std::process::abort(),
        }
    }
    match parse("[1, 2") {
        Ok(_) => std::process::abort(),
        Err(e) => check(e.line() == 1 && e.is_eof()),
    }
    check(same(
        point(3i64, 4i64).to_string().as_str(),
        "{\"x\":3,\"y\":4}",
    ));
    // HashMap<String, u32>, from Rust's std
    let mut counts = Counts::new();
    {
        let h = "to be or not to be";
        count_words(h, &mut counts);
    }
    check(counts.len() == 4);
    0
}

fn main() -> std::process::ExitCode {
    std::process::ExitCode::from(run() as u8)
}

fn serde_name<'k>(v: &'k Value) -> Option<&'k str> {
    match v.get("name") {
        Some(name) => name.as_str(),
        None => None,
    }
}
