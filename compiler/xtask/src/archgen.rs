//! The instruction files of `foundation::arch`, made by `cargo xtask std` from
//! a template for each architecture, `foundation/arch/<arch>.template`.
//!
//! A template is Proverb with these lines between:
//!
//! | line | meaning |
//! |---|---|
//! | `#table t A B` .. `#end` | a table with the columns `A` and `B`, one row a line, with ` \| ` between cells |
//! | `#each t` .. `#end` | the lines between, once for each row of `t` |
//! | `#let n` .. `#end` | a name for the lines between, which stand where `#use n` is |
//! | `#if x = y` .. `#end` | the lines between, if the two texts are equal; `#if x != y` if not |
//! | `//# ..` | a note that is not copied |
//!
//! A cell that is `''` is empty, and one may hold `$B` of the row around it.
//!
//! `$A`, or `${A}` before a letter, stands for the cell of the row, also in a `#use`, in the name after it
//! and in an `#if`. A column `W` is a width in bits, and gives these too:
//!
//! | | |
//! |---|---|
//! | `$POW`, `$MAX` | how many values it has, and the largest |
//! | `$HALF` | the least value whose highest bit is 1 |
//! | `$REG` | what an operand's name takes in the text of an x86-64 instruction: `:32`, and nothing for 64 bits |
//! | `$GET` | the method that reads a register at that width: `u32()`, and `get()` for 64 bits |

use std::collections::BTreeMap;

type Row = BTreeMap<String, String>;

#[derive(Default)]
struct Template<'a> {
    tables: BTreeMap<&'a str, Vec<Row>>,
    blocks: BTreeMap<&'a str, &'a [&'a str]>,
}

/// What the template `text` stands for, not formatted yet.
pub fn expand(text: &str) -> Result<String, String> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = String::new();
    Template::default().lines(&lines, &Row::new(), 0, &mut out)?;
    Ok(out)
}

/// A line that directs the generator, as its word and what follows.
fn directive(line: &str) -> Option<(&str, &str)> {
    let rest = line.trim().strip_prefix('#')?;
    let (word, rest) = rest.split_once(' ').unwrap_or((rest, ""));
    let known = ["table", "each", "let", "use", "if", "end"];
    known.contains(&word).then_some((word, rest.trim()))
}

/// The lines up to the `#end` that closes the block which starts before
/// `lines`.
fn block<'a, 'b>(lines: &'b [&'a str]) -> Result<&'b [&'a str], String> {
    let mut open = 1;
    for (i, line) in lines.iter().enumerate() {
        match directive(line) {
            Some(("end", _)) => open -= 1,
            Some(("use", _)) | None => {}
            Some(_) => open += 1,
        }
        if open == 0 {
            return Ok(&lines[..i]);
        }
    }
    Err("no `#end` closes this block".to_string())
}

impl<'a> Template<'a> {
    fn lines(
        &mut self,
        lines: &'a [&'a str],
        row: &Row,
        depth: usize,
        out: &mut String,
    ) -> Result<(), String> {
        if depth > 16 {
            return Err("a block uses itself".to_string());
        }
        let mut at = 0;
        while at < lines.len() {
            let line = lines[at];
            at += 1;
            let Some((word, rest)) = directive(line) else {
                if !line.trim_start().starts_with("//#") {
                    out.push_str(&fill(line, row)?);
                    out.push('\n');
                }
                continue;
            };
            if word == "end" {
                return Err("an `#end` that closes nothing".to_string());
            }
            let within = |e: String| format!("`{}`: {e}", line.trim());
            if word == "use" {
                let name = fill(rest, row).map_err(within)?;
                let block = self.blocks.get(&name[..]).copied();
                let block = block.ok_or_else(|| within(format!("no block `{name}`")))?;
                self.lines(block, row, depth + 1, out).map_err(within)?;
                continue;
            }
            let inner = block(&lines[at..]).map_err(within)?;
            at += inner.len() + 1;
            match word {
                "table" => {
                    let (name, rows) = table(rest, inner).map_err(within)?;
                    self.tables.insert(name, rows);
                }
                "each" => {
                    let rows = self.tables.get(rest).cloned();
                    for mut r in rows.ok_or_else(|| within("no such table".to_string()))? {
                        r.extend(row.iter().map(|(k, v)| (k.clone(), v.clone())));
                        self.lines(inner, &r, depth + 1, out).map_err(within)?;
                    }
                }
                "let" => {
                    self.blocks.insert(rest, inner);
                }
                _ => {
                    let (a, b, equal) = match rest.split_once(" != ") {
                        Some((a, b)) => (a, b, false),
                        None => {
                            let sides = rest.split_once(" = ");
                            let (a, b) =
                                sides.ok_or_else(|| within("compares nothing".to_string()))?;
                            (a, b, true)
                        }
                    };
                    let (a, b) = (fill(a, row)?, fill(b, row)?);
                    if (a.trim() == b.trim()) == equal {
                        self.lines(inner, row, depth + 1, out).map_err(within)?;
                    }
                }
            }
        }
        Ok(())
    }
}

/// A table's name and rows, from what follows `#table` and the lines below.
fn table<'a>(head: &'a str, lines: &[&str]) -> Result<(&'a str, Vec<Row>), String> {
    let mut words = head.split_whitespace();
    let name = words.next().ok_or("a table has a name")?;
    let columns: Vec<&str> = words.collect();
    let mut rows = vec![];
    for line in lines.iter().map(|l| l.trim()) {
        if line.is_empty() || line.starts_with("//#") {
            continue;
        }
        let cells: Vec<&str> = line.split(" | ").map(str::trim).collect();
        if cells.len() != columns.len() {
            return Err(format!("`{line}` has not {} cells", columns.len()));
        }
        let cells = cells
            .iter()
            .map(|c| if *c == "''" { "" } else { c }.to_string());
        let mut row: Row = columns.iter().map(|c| c.to_string()).zip(cells).collect();
        if let Some(width) = row.get("W") {
            let width: u32 = width
                .parse()
                .map_err(|_| format!("the width of `{line}`"))?;
            row.extend(of_width(width));
        }
        rows.push(row);
    }
    Ok((name, rows))
}

fn of_width(w: u32) -> [(String, String); 5] {
    let values = 1u128 << w;
    let whole = w == 64;
    [
        ("POW", values.to_string()),
        ("MAX", (values - 1).to_string()),
        ("HALF", (values / 2).to_string()),
        (
            "REG",
            if whole {
                String::new()
            } else {
                format!(":{w}")
            },
        ),
        (
            "GET",
            if whole {
                "get()".to_string()
            } else {
                format!("u{w}()")
            },
        ),
    ]
    .map(|(k, v)| (k.to_string(), v))
}

/// `line` with each `$NAME` replaced by its cell in `row`, and those in the
/// cell too.
fn fill(line: &str, row: &Row) -> Result<String, String> {
    let mut parts = line.split('$');
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let braced = part.strip_prefix('{').and_then(|p| p.split_once('}'));
        let (name, rest) = braced.unwrap_or_else(|| {
            let end = part.find(|c: char| !c.is_ascii_alphanumeric());
            part.split_at(end.unwrap_or(part.len()))
        });
        let cell = row.get(name);
        let cell = cell.ok_or_else(|| format!("no column `{name}` for `{}`", line.trim()))?;
        if cell.contains(&format!("${name}")) {
            return Err(format!("the cell `{cell}` names itself"));
        }
        out.push_str(&fill(cell, row)?);
        out.push_str(rest);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::expand;

    #[test]
    fn a_block_is_written_for_each_row_at_its_width() {
        let text = "\
//# a note
#let small
  x < $POW $GET
#end
#table ops Name W
add | 64
add8 | 8
#end
#each ops
fn $Name {d$REG}
#if $W != 64
#use small
#end
#end
last";
        let made = "fn add {d}\nfn add8 {d:8}\n  x < 256 u8()\nlast\n";
        assert_eq!(expand(text).as_deref(), Ok(made));
    }

    #[test]
    fn mistakes_are_named() {
        for (text, says) in [
            ("#each t\n#end", "no such table"),
            ("#use b", "no block `b`"),
            ("#let b\n#use b\n#end\n#use b", "a block uses itself"),
            ("#let b", "no `#end` closes this block"),
            ("#end", "an `#end` that closes nothing"),
            ("fn $Name", "no column `Name`"),
            ("#table t A B\n1\n#end", "has not 2 cells"),
        ] {
            let e = expand(text).expect_err(text);
            assert!(e.contains(says), "{text}: {e}");
        }
    }
}
