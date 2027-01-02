//! The decision register: one file per owner decision under
//! `design/decisions/`, and the index `cargo xtask decisions` writes from
//! them. See `design/decision-register.md` for the rules.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

pub const DIR: &str = "design/decisions";
const GUIDE: &str = "design/decisions/README.md";
const INDEX: &str = "design/decisions/INDEX.md";
const INDEX_HEADER: &str = "| Decision | Date (UTC) | Rules or area | Aliases |";

/// The lines that follow the title, in the order they are written.
const FIELDS: &[&str] = &[
    "Aliases",
    "Date (UTC)",
    "Rules or area",
    "Source",
    "Serves",
    "Recorded in",
    "Audit",
    "Superseded by",
];
const OPTIONAL: &[&str] = &["Superseded by"];

pub struct Decision {
    pub slug: String,
    pub title: String,
    pub fields: BTreeMap<String, String>,
    /// what is wrong with the file, if anything
    pub problems: Vec<String>,
}

impl Decision {
    fn field(&self, key: &str) -> &str {
        self.fields.get(key).map(String::as_str).unwrap_or("")
    }

    /// The `Dn` numbers the decision had in the one-table register.
    pub fn aliases(&self) -> Vec<&str> {
        let a = self.field("Aliases");
        if a == "—" {
            return Vec::new();
        }
        a.split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .collect()
    }
}

fn valid_alias(a: &str) -> bool {
    a.len() > 1 && a.starts_with('D') && a[1..].chars().all(|c| c.is_ascii_digit())
}

/// `YYYY-MM-DD` at the start, perhaps after `before `.
fn valid_date(d: &str) -> bool {
    let d = d.strip_prefix("before ").unwrap_or(d);
    let b = d.as_bytes();
    b.len() >= 10
        && b[..10].iter().enumerate().all(|(i, c)| {
            if i == 4 || i == 7 {
                *c == b'-'
            } else {
                c.is_ascii_digit()
            }
        })
}

pub fn parse(slug: &str, text: &str) -> Decision {
    let mut problems = Vec::new();
    let mut lines = text.lines();
    let title = match lines.next().and_then(|l| l.strip_prefix("# ")) {
        Some(t) if !t.trim().is_empty() => t.trim().to_string(),
        _ => {
            problems.push("the first line is the decision, as `# ...`".to_string());
            String::new()
        }
    };
    let mut fields = BTreeMap::new();
    let mut order = Vec::new();
    for line in lines {
        if line.trim().is_empty() {
            continue;
        }
        match line
            .strip_prefix("- **")
            .and_then(|rest| rest.split_once(":**"))
        {
            Some((key, value)) if FIELDS.contains(&key) => {
                if fields
                    .insert(key.to_string(), value.trim().to_string())
                    .is_some()
                {
                    problems.push(format!("`{key}` is given twice"));
                }
                order.push(key.to_string());
            }
            Some((key, _)) => problems.push(format!("`{key}` is not a field of a decision")),
            None => problems.push(format!(
                "after the title a decision has only its `- **Field:** value` lines, not `{line}`"
            )),
        }
    }
    for key in FIELDS {
        if !OPTIONAL.contains(key) && fields.get(*key).is_none_or(|v| v.is_empty()) {
            problems.push(format!(
                "missing `- **{key}:**` (write `—` when it has none)"
            ));
        }
    }
    let expected: Vec<&str> = FIELDS
        .iter()
        .copied()
        .filter(|k| fields.contains_key(*k))
        .collect();
    if order != expected {
        problems.push(format!("the fields are in the order {}", FIELDS.join(", ")));
    }
    let d = Decision {
        slug: slug.to_string(),
        title,
        fields,
        problems,
    };
    let mut problems = Vec::new();
    for a in d.aliases() {
        if !valid_alias(a) {
            problems.push(format!(
                "`{a}` is not an alias; aliases are `Dn` numbers, or `—`"
            ));
        }
    }
    if !d.field("Date (UTC)").is_empty() && !valid_date(d.field("Date (UTC)")) {
        problems.push("the date begins `YYYY-MM-DD`".to_string());
    }
    Decision {
        problems: d.problems.into_iter().chain(problems).collect(),
        ..d
    }
}

/// Every decision in slug order.
pub fn all(root: &Path) -> Vec<Decision> {
    let guide = root.join(GUIDE);
    let index = root.join(INDEX);
    crate::repo::files(&root.join(DIR), "md")
        .into_iter()
        .filter(|p| p != &guide && p != &index)
        .filter_map(|p| {
            let slug = p.file_stem()?.to_string_lossy().to_string();
            Some(match fs::read_to_string(&p) {
                Ok(text) => parse(&slug, &text),
                Err(e) => Decision {
                    slug,
                    title: String::new(),
                    fields: BTreeMap::new(),
                    problems: vec![format!("cannot read the decision: {e}")],
                },
            })
        })
        .collect()
}

/// The slug a `Superseded by` line links to: `[text](slug.md)`.
fn link_target(value: &str) -> Option<&str> {
    let (_, rest) = value.split_once("](")?;
    rest.split_once(".md)").map(|(slug, _)| slug)
}

/// A table cell: one line, with `|` escaped.
fn cell(s: &str) -> String {
    s.replace('|', "\\|")
}

/// The text of the index as the files now stand.
fn render(decisions: &[Decision]) -> String {
    let mut out = String::from(
        "# Decisions\n\n\
         Every owner decision, one file each, as described in\n\
         [the decision register](../decision-register.md). Generated by\n\
         `cargo xtask decisions`.\n\n",
    );
    out.push_str(INDEX_HEADER);
    out.push_str("\n|---|---|---|---|\n");
    for d in decisions {
        let mut title = format!("[{}]({}.md)", cell(&d.title), d.slug);
        if let Some(by) = d.fields.get("Superseded by") {
            title.push_str(&format!(" (superseded by {})", cell(by)));
        }
        out.push_str(&format!(
            "| {title} | {} | {} | {} |\n",
            cell(d.field("Date (UTC)")),
            cell(d.field("Rules or area")),
            cell(d.field("Aliases")),
        ));
    }
    out
}

/// Write the index.
pub fn write(root: &Path) -> bool {
    let decisions = all(root);
    let text = render(&decisions);
    match fs::write(root.join(INDEX), &text) {
        Ok(()) => {
            println!("{INDEX}: {} decisions", decisions.len());
            true
        }
        Err(e) => {
            eprintln!("error: cannot write {INDEX}: {e}");
            false
        }
    }
}

/// Each decision is well formed, aliases are unique, and links resolve.
pub fn check(root: &Path, r: &mut crate::Report) {
    if fs::read_to_string(root.join(GUIDE)).is_ok_and(|text| text.contains(INDEX_HEADER)) {
        r.error(
            GUIDE,
            "restore the guide; generate the local index with `cargo xtask decisions`",
        );
    }
    let decisions = all(root);
    if decisions.is_empty() {
        r.error(DIR, "the decision register is empty");
    }
    let slugs: std::collections::BTreeSet<&str> =
        decisions.iter().map(|d| d.slug.as_str()).collect();
    let mut aliases: BTreeMap<&str, &str> = BTreeMap::new();
    for d in &decisions {
        let at = format!("{DIR}/{}.md", d.slug);
        if !crate::valid_name(&d.slug) {
            r.error(
                &at,
                "a decision's slug is lowercase words joined by hyphens",
            );
        }
        for p in &d.problems {
            r.error(&at, p);
        }
        for a in d.aliases() {
            if let Some(first) = aliases.insert(a, &d.slug) {
                r.error(&at, format!("alias {a} is already {DIR}/{first}.md"));
            }
        }
        if let Some(by) = d.fields.get("Superseded by") {
            match link_target(by) {
                Some(s) if s == d.slug => r.error(&at, "a decision does not supersede itself"),
                Some(s) if slugs.contains(s) => {}
                _ => r.error(
                    &at,
                    "`Superseded by` links the later decision's file: `[name](slug.md)`",
                ),
            }
        }
    }
}

/// Keep source records and reject a committed copy of the generated index.
pub fn pr_check(changed: &[(char, String)], errors: &mut Vec<String>) {
    for (status, path) in changed {
        if path == INDEX {
            if *status != 'D' {
                errors.push(format!("{INDEX}: keep the generated decision index local"));
            }
        } else if *status == 'D' && path.starts_with(DIR) && !path.ends_with("README.md") {
            errors.push(format!(
                "{path}: a decision is never deleted or renamed; mark it superseded instead"
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOOD: &str = "# Keep it simple\n\n- **Aliases:** D4, D5\n- **Date (UTC):** 2026-12-08 10:00Z\n- **Rules or area:** all\n- **Source:** notes\n- **Serves:** P2\n- **Recorded in:** spec\n- **Audit:** —\n";

    #[test]
    fn a_decision_is_read() {
        let d = parse("keep-it-simple", GOOD);
        assert!(d.problems.is_empty(), "{:?}", d.problems);
        assert_eq!(d.title, "Keep it simple");
        assert_eq!(d.aliases(), vec!["D4", "D5"]);
    }

    #[test]
    fn missing_misordered_and_bad_fields_are_reported() {
        let missing = parse("x", &GOOD.replace("- **Serves:** P2\n", ""));
        assert!(missing.problems.iter().any(|p| p.contains("Serves")));
        let swapped = GOOD.replace(
            "- **Source:** notes\n- **Serves:** P2\n",
            "- **Serves:** P2\n- **Source:** notes\n",
        );
        assert!(
            parse("x", &swapped)
                .problems
                .iter()
                .any(|p| p.contains("order"))
        );
        let date = parse("x", &GOOD.replace("2026-12-08", "12-08"));
        assert!(date.problems.iter().any(|p| p.contains("YYYY-MM-DD")));
        let alias = parse("x", &GOOD.replace("D4, D5", "4"));
        assert!(alias.problems.iter().any(|p| p.contains("alias")));
        assert!(
            !parse("x", &GOOD.replace("# Keep it simple", "Keep"))
                .problems
                .is_empty()
        );
    }

    #[test]
    fn no_aliases_and_before_dates() {
        let d = parse(
            "x",
            &GOOD
                .replace("D4, D5", "—")
                .replace("2026-12-08 10:00Z", "before 2026-12-08"),
        );
        assert!(d.problems.is_empty(), "{:?}", d.problems);
        assert!(d.aliases().is_empty());
    }

    #[test]
    fn a_deleted_decision_is_an_error() {
        let mut errors = Vec::new();
        pr_check(
            &[
                ('D', "design/decisions/a.md".to_string()),
                ('M', "design/decisions/b.md".to_string()),
                ('A', "design/decisions/c.md".to_string()),
            ],
            &mut errors,
        );
        assert_eq!(errors.len(), 1);
        assert!(errors[0].starts_with("design/decisions/a.md"));
    }

    #[test]
    fn a_committed_generated_index_is_an_error() {
        let mut errors = Vec::new();
        pr_check(&[('A', INDEX.to_string())], &mut errors);
        assert_eq!(
            errors,
            [format!("{INDEX}: keep the generated decision index local")]
        );
    }

    #[test]
    fn decisions_are_checked_and_rendered_from_the_source_files() {
        let root = std::env::temp_dir().join(format!("proverb-decisions-{}", std::process::id()));
        fs::create_dir_all(root.join(DIR)).unwrap();
        fs::write(root.join(DIR).join("keep-it-simple.md"), GOOD).unwrap();

        let mut report = crate::Report::default();
        check(&root, &mut report);
        assert!(report.errors.is_empty(), "{:?}", report.errors);
        assert!(write(&root));
        let initial = fs::read_to_string(root.join(INDEX)).unwrap();
        assert!(initial.contains("[Keep it simple](keep-it-simple.md)"));

        fs::write(
            root.join(DIR).join("another.md"),
            GOOD.replace("Keep it simple", "Another decision"),
        )
        .unwrap();
        check(&root, &mut report);
        assert!(
            report
                .errors
                .iter()
                .any(|e| e.contains("alias D4 is already"))
        );
        assert!(write(&root));
        let updated = fs::read_to_string(root.join(INDEX)).unwrap();
        assert!(updated.contains("[Another decision](another.md)"));
        assert!(!updated.contains("(INDEX.md)"));

        fs::write(root.join(GUIDE), initial).unwrap();
        check(&root, &mut report);
        assert!(report.errors.iter().any(|e| e.starts_with(GUIDE)));
        fs::remove_dir_all(root).unwrap();
    }
}
