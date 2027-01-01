//! `*x` on a borrowed name is the value there, which the name stands for
//! until it is a reference (`refs.value`), and `x` by itself is that borrow
//! where one is wanted. So neither changes a program.

use proverb_resolve::{Def, PackageSource, Resolved, parse_all, resolve_beside};
use proverb_syntax::{Kind as K, Node};
use proverb_types::readings::readings;
use proverb_types::{Checked, Mode, check_beside_prefix, typed_out};
use std::fs;
use std::path::{Path, PathBuf};

fn accepted() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.to_string_lossy().ends_with(".accept.prvb") {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus");
    walk(&root, &mut out);
    out.sort();
    out
}

/// What is written at each use of a borrowed name in run-time code.
#[derive(Clone, Copy)]
enum Form {
    /// the spelling before `*x`: `x` for `*x`, and the argument `&x` or
    /// `&mut x` for `x`
    Old,
    /// `(*x)` for `x`
    Star,
    /// `x` for the argument `&x` or `&mut x`
    Bare,
    /// what `readings` says to write, at each place whose meaning changes
    Moved,
}

/// An edit of a file: a range, and what stands there instead.
type Edit = (usize, usize, String);

/// Logical code, where a borrowed name is written by itself, and the places
/// of permissions, which are not references.
fn logical(n: Node<'_>) -> bool {
    n.kind().is_type_node()
        || matches!(
            n.kind(),
            K::Needs
                | K::Gives
                | K::WhereClause
                | K::ProveExpr
                | K::AssumeExpr
                | K::UnfoldExpr
                | K::DecideExpr
                | K::ClassicalExpr
                | K::ModelExpr
                | K::SnapExpr
                | K::FinalExpr
                | K::QuantExpr
                | K::PermEntry
                | K::NamedPerms
                | K::CaptureList
        )
}

struct Uses<'a> {
    resolved: &'a Resolved,
    checked: &'a Checked,
    file: proverb_resolve::FileId,
    body: usize,
    form: Form,
    edits: Vec<Edit>,
}

impl Uses<'_> {
    /// The mode of the borrow that the path `n` names, if it is one.
    fn borrowed(&self, n: Node<'_>) -> Option<Mode> {
        if n.kind() != K::PathExpr {
            return None;
        }
        let name = n
            .subtree()
            .filter(|t| matches!(t.kind(), K::Ident | K::SelfLower))
            .collect::<Vec<_>>();
        let [name] = name[..] else { return None };
        let file = self.resolved.world.file(self.file);
        let Some(Def::Local(local)) = self.resolved.files[self.file.0 as usize]
            .uses
            .def(name.index())
        else {
            return None;
        };
        let mut at = Some(file.parsed.tree.node(local.decl));
        while let Some(n) = at {
            // a permission is no reference
            if n.kind() == K::ContractItem {
                return None;
            }
            at = n.parent();
        }
        let body = self.checked.bodies[self.body].as_ref()?;
        let mode = body.locals.get(&local.decl)?.mode;
        (mode != Mode::Val).then_some(mode)
    }

    /// Whether the name `n` is an argument of a parameter taken by a borrow:
    /// it is that borrow, and `*n` would be a value.
    fn lent_as_it_is(&self, n: Node<'_>) -> bool {
        self.wanted(n).is_some_and(|m| m != Mode::Val)
    }

    /// The mode of the parameter that `n` is an argument of.
    fn wanted(&self, n: Node<'_>) -> Option<Mode> {
        let args = n.parent().filter(|p| p.kind() == K::Args)?;
        let call = args.parent().expect("the call of the arguments");
        let body = self.checked.bodies[self.body].as_ref();
        let called = body.and_then(|b| b.calls.get(&call.index()))?;
        let called = &self.checked.sigs.fns[called.function.0 as usize];
        let at = (args.children().filter(|c| !c.is_token()))
            .position(|c| c.index() == n.index())
            .expect("one of the arguments");
        // `Trait::method(x, y)` has its receiver as the first argument
        let receiver = (called.receiver.as_ref())
            .map(|r| r.0)
            .filter(|_| call.kind() == K::CallExpr);
        match receiver {
            Some(mode) if at == 0 => Some(mode),
            Some(_) => called.params.get(at - 1).map(|p| p.mode),
            None => called.params.get(at).map(|p| p.mode),
        }
    }

    fn walk(&mut self, n: Node<'_>) {
        if logical(n) {
            return;
        }
        // a name that has its star already
        let starred = (n.kind() == K::DerefExpr && n.child(K::Star).is_some())
            .then(|| n.children().find(|c| !c.is_token()))
            .flatten()
            .filter(|c| self.borrowed(*c).is_some());
        if let Some(name) = starred {
            if matches!(self.form, Form::Old) {
                let (from, to) = (n.span().start as usize, name.span().start as usize);
                self.edits.push((from, to, String::new()));
            }
            return;
        }
        if matches!(self.form, Form::Old) {
            if self.borrowed(n).is_some() {
                let at = n.span().start as usize;
                match self.wanted(n) {
                    Some(Mode::Shr) => self.edits.push((at, at, "&".into())),
                    Some(Mode::Mut) => self.edits.push((at, at, "&mut ".into())),
                    _ => {}
                }
                return;
            }
        } else if matches!(self.form, Form::Bare) {
            if n.kind() == K::RefExpr
                && n.parent().is_some_and(|p| p.kind() == K::Args)
                && let Some(inner) = n.children().find(|c| !c.is_token())
                && let Some(held) = self.borrowed(inner)
                && (held == Mode::Mut || n.child(K::Mut).is_none())
            {
                let (from, to) = (n.span().start as usize, inner.span().start as usize);
                self.edits.push((from, to, String::new()));
            }
        } else if self.borrowed(n).is_some() && !self.lent_as_it_is(n) {
            let span = n.span();
            let (from, to) = (span.start as usize, span.end as usize);
            let text = &self.resolved.world.file(self.file).text[from..to];
            self.edits.push((from, to, format!("(*{text})")));
            return;
        }
        // after `by` and `#` comes a proof
        let only = matches!(n.kind(), K::ByExpr | K::WithPerms);
        for (i, c) in n.children().filter(|c| !c.is_token()).enumerate() {
            if !only || i == 0 {
                self.walk(c);
            }
        }
    }
}

/// The edits of each file that put `form` at each use.
fn edits(
    resolved: &Resolved,
    checked: &Checked,
    form: Form,
) -> std::collections::BTreeMap<u32, Vec<Edit>> {
    let mut edits = std::collections::BTreeMap::<u32, Vec<Edit>>::new();
    if matches!(form, Form::Moved) {
        for r in readings(resolved, checked).into_iter().filter(|r| !r.later) {
            let at = |s: proverb_syntax::Span| (s.start as usize, s.end as usize);
            let new = (r.edits.into_iter()).map(|(s, t)| (at(s).0, at(s).1, t));
            edits.entry(r.file.0).or_default().extend(new);
        }
        return edits;
    }
    for (i, f) in checked.sigs.fns.iter().enumerate() {
        if f.logic || !checked.bodies.get(i).is_some_and(Option::is_some) {
            continue;
        }
        let file = resolved.world.file(f.file);
        let Some(block) = file.parsed.tree.node(f.node).child(K::Block) else {
            continue;
        };
        let mut uses = Uses {
            resolved,
            checked,
            file: f.file,
            body: i,
            form,
            edits: Vec::new(),
        };
        uses.walk(block);
        edits.entry(f.file.0).or_default().extend(uses.edits);
    }
    edits
}

/// A tree without the syntax nodes that its parts come from.
fn without_nodes(value: &mut serde_json::Value) {
    match value {
        serde_json::Value::Object(map) => {
            map.remove("node");
            // the label that a `try` block makes up has its node
            if let Some(serde_json::Value::String(label)) = map.get_mut("label")
                && label.starts_with("try ")
            {
                label.truncate(3);
            }
            // each strategy is a pair with the node it is written at
            if let Some(serde_json::Value::Array(all)) = map.get_mut("strategies") {
                for pair in all {
                    pair[0].take();
                }
            }
            // `match &x.f` states the borrow that `match x.f` makes when its
            // patterns only look
            if let Some(subject) = map.get_mut("scrutinee")
                && let Some(place) = subject.pointer_mut("/kind/borrow/place")
            {
                *subject = place.take();
            }
            map.values_mut().for_each(without_nodes);
        }
        serde_json::Value::Array(all) => all.iter_mut().for_each(without_nodes),
        _ => {}
    }
}

fn trees(resolved: &Resolved, checked: &Checked) -> Vec<String> {
    typed_out::emit_all(resolved, checked)
        .into_iter()
        .map(|(_, tree)| match tree {
            Ok(decl) => {
                let mut value = serde_json::to_value(&decl).unwrap();
                without_nodes(&mut value);
                value.to_string()
            }
            Err(why) => format!("no tree: {}", why.what),
        })
        .collect()
}

/// The sources with `form` at each use, if there is any.
fn rewritten(
    sources: &[PackageSource],
    resolved: &Resolved,
    checked: &Checked,
    form: Form,
) -> Option<Vec<PackageSource>> {
    let mut after = sources.to_vec();
    let mut any = false;
    for (file, mut edits) in edits(resolved, checked, form) {
        // what a derive writes follows the text of the file
        let whole = &resolved.world.file(proverb_resolve::FileId(file)).text;
        let files = after.iter_mut().flat_map(|p| p.files.iter_mut());
        let (_, text) = (files.into_iter())
            .find(|(_, text)| whole.starts_with(&**text))
            .expect("the file of the program");
        edits.retain(|e| e.1 <= text.len());
        edits.sort();
        edits.dedup();
        any |= !edits.is_empty();
        let mut new = text.to_string();
        for (from, to, with) in edits.into_iter().rev() {
            new.replace_range(from..to, &with);
        }
        *text = new.into();
    }
    any.then_some(after)
}

fn changes_nothing(form: Form) {
    let target = proverb_target::Target::host();
    let std = proverb_resolve::StdPrefix::new(target, 0);
    let types = proverb_types::TypesPrefix::new(&std, 0);
    let programs = accepted();
    let found = proverb_resolve::in_parallel(programs.len(), 0, |i| {
        let source = fs::read_to_string(&programs[i]).unwrap();
        let sources = PackageSource::from_example(&source);
        let resolved = resolve_beside(&std, sources.clone(), parse_all(&sources, 1), 1);
        if resolved.errors() > 0 {
            return None;
        }
        let checked = check_beside_prefix(&types, &resolved, 1, true, target);
        if checked.errors() > 0 {
            return None;
        }
        // the examples are written with `*x` by now, so each form but the
        // old one starts from the old spelling
        let (sources, resolved, checked) = match form {
            Form::Old => (sources, resolved, checked),
            _ => match rewritten(&sources, &resolved, &checked, Form::Old) {
                None => (sources, resolved, checked),
                Some(old) => {
                    let resolved = resolve_beside(&std, old.clone(), parse_all(&old, 1), 1);
                    let checked = check_beside_prefix(&types, &resolved, 1, true, target);
                    // the test of the old form says what is wrong
                    if resolved.errors() + checked.errors() > 0 {
                        return None;
                    }
                    (old, resolved, checked)
                }
            },
        };
        let after = rewritten(&sources, &resolved, &checked, form)?;
        // `match r.slots[i]` with an arm that writes reaches the element by
        // `index`, and the borrow that it should state, by `index_mut`
        let written = "ops-union/union-in-a-part.accept.prvb";
        if matches!(form, Form::Moved) && programs[i].ends_with(written) {
            return None;
        }
        let name = programs[i].display();
        let again = resolve_beside(&std, after.clone(), parse_all(&after, 1), 1);
        if again.errors() > 0 {
            return Some(Err(format!("{name}\n{}", again.render())));
        }
        let rechecked = check_beside_prefix(&types, &again, 1, true, target);
        if rechecked.errors() > 0 {
            return Some(Err(format!("{name}\n{}", rechecked.render(&again))));
        }
        // a check that keeps no details, as `proverb check` can be
        let brief = check_beside_prefix(&types, &again, 1, false, target);
        if brief.errors() > 0 {
            return Some(Err(format!(
                "{name}, without details\n{}",
                brief.render(&again)
            )));
        }
        if matches!(form, Form::Moved) {
            let left = readings(&again, &rechecked);
            let left = left.iter().find(|r| {
                let text = &again.world.file(r.file).text;
                let written = |p: &PackageSource| {
                    p.files
                        .iter()
                        .any(|(_, t)| text.starts_with(&**t) && (r.span.end as usize) <= t.len())
                };
                !r.later && !r.edits.is_empty() && after.iter().any(written)
            });
            if let Some(r) = left {
                let text: &str = &again.world.file(r.file).text;
                let (from, to) = (r.span.start as usize, r.span.end as usize);
                let line = text[..from].rfind('\n').map_or(0, |i| i + 1);
                let end = text[to..].find('\n').map_or(text.len(), |i| to + i);
                return Some(Err(format!(
                    "{name}: left {:?} `{}` in {}",
                    r.form,
                    &text[from..to],
                    &text[line..end]
                )));
            }
        }
        let (was, is) = (trees(&resolved, &checked), trees(&again, &rechecked));
        Some(match was.iter().zip(&is).find(|(a, b)| a != b) {
            _ if was.len() != is.len() => Err(format!("{name}: another number of trees")),
            Some((a, b)) => {
                let same = a.bytes().zip(b.bytes()).take_while(|(a, b)| a == b).count();
                let near = |t: &str| t.chars().skip(same.saturating_sub(120)).take(360).collect();
                let (a, b): (String, String) = (near(a), near(b));
                Err(format!("{name}: another program\n  was {a}\n  is  {b}"))
            }
            None => Ok(()),
        })
    });
    let found: Vec<_> = found.into_iter().flatten().collect();
    let wrong: Vec<_> = found.iter().filter_map(|r| r.as_ref().err()).collect();
    println!(
        "{} programs rewritten, {} changed",
        found.len(),
        wrong.len()
    );
    assert!(
        found.len() > 50,
        "only {} programs use a borrowed name",
        found.len()
    );
    let shown = wrong.iter().take(40).map(|w| w.as_str());
    assert!(
        wrong.is_empty(),
        "{}",
        shown.collect::<Vec<_>>().join("\n\n")
    );
}

#[test]
fn without_its_star_a_program_is_the_same() {
    changes_nothing(Form::Old);
}

#[test]
fn a_star_on_a_borrowed_name_changes_no_program() {
    changes_nothing(Form::Star);
}

#[test]
fn a_borrowed_name_is_its_own_borrow_in_an_argument() {
    changes_nothing(Form::Bare);
}

#[test]
fn what_is_said_to_change_is_rewritten_to_the_same_program() {
    changes_nothing(Form::Moved);
}

/// The program with every edit that is right today, and what is said of
/// each place: its form, and whether it has to wait.
fn moved(source: &str) -> (String, Vec<String>) {
    let target = proverb_target::Target::host();
    let std = proverb_resolve::StdPrefix::new(target, 0);
    let types = proverb_types::TypesPrefix::new(&std, 0);
    let sources = PackageSource::from_example(source);
    let resolved = resolve_beside(&std, sources.clone(), parse_all(&sources, 1), 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_beside_prefix(&types, &resolved, 1, true, target);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let (mut edits, mut said) = (Vec::new(), Vec::new());
    for r in readings(&resolved, &checked) {
        let (from, to) = (r.span.start as usize, r.span.end as usize);
        let wait = match (r.later, r.edits.is_empty()) {
            (true, _) => ", later",
            (_, true) => ", by hand",
            _ => "",
        };
        said.push(format!("{:?} `{}`{wait}", r.form, &source[from..to]));
        if !r.later {
            edits.extend(r.edits);
        }
    }
    edits.sort_by_key(|(span, _)| (span.start, span.end));
    let mut new = source.to_string();
    for (span, text) in edits.into_iter().rev() {
        new.replace_range(span.start as usize..span.end as usize, &text);
    }
    (new, said)
}

/// Each form that will change, as the plan lists them.
#[test]
fn each_form_that_changes_is_found() {
    let cases = [
        // a name used as a value, also where no name is written for it
        ("fn f(x: &u32) -> u32 { x }", "fn f(x: &u32) -> u32 { *x }"),
        (
            "fn f(x: &u32) -> u64 { x as u64 }",
            "fn f(x: &u32) -> u64 { *x as u64 }",
        ),
        (
            "fn f(x: &mut u32) { x = 1; }",
            "fn f(x: &mut u32) { *x = 1; }",
        ),
        (
            "fn f(x: &u32) -> P { P { x } }",
            "fn f(x: &u32) -> P { P { x: *x } }",
        ),
        (
            "fn f(x: &Option<u32>) -> Option<u32> { Option::Some(x?) }",
            "fn f(x: &Option<u32>) -> Option<u32> { Option::Some((*x)?) }",
        ),
        // the result of a call
        (
            "fn f(p: &P) -> u32 { part(p) }",
            "fn f(p: &P) -> u32 { *part(p) }",
        ),
        // a dot follows a borrow by itself
        ("fn f(p: &P) -> u32 { p.x }", "fn f(p: &P) -> u32 { p.x }"),
        // `&x`, as an argument and elsewhere
        (
            "fn f(p: &P) -> &u32 { part(&p) }",
            "fn f(p: &P) -> &u32 { part(p) }",
        ),
        (
            "fn f(p: &P) -> u32 { let q = &p; q.x }",
            "fn f(p: &P) -> u32 { let q = &*p; q.x }",
        ),
        // what a function returns by a borrow
        (
            "fn f(p: &P) -> &u32 { p.x }",
            "fn f(p: &P) -> &u32 { &p.x }",
        ),
        (
            "fn f(p: &mut P) -> &mut u32 { return p.x; }",
            "fn f(p: &mut P) -> &mut u32 { return &mut p.x; }",
        ),
        ("fn f(p: &P) -> &P { p }", "fn f(p: &P) -> &P { p }"),
        // logical code reads the value by the name itself
        (
            "logic fn keep(p: Nat -> Prop, h: @(p(0))) -> @(p(0)) { h }
fn f(x: &u32) -> u32 { let _h: @(x === x) = keep(|k: Nat| x === x, _); x }",
            "logic fn keep(p: Nat -> Prop, h: @(p(0))) -> @(p(0)) { h }
fn f(x: &u32) -> u32 { let _h: @(x === x) = keep(|k: Nat| x === x, _); *x }",
        ),
        // the proofs belong to the return
        (
            "fn f(x: &u32) -> (r: u32) gives(@(r === x)) { x # (_) }",
            "fn f(x: &u32) -> (r: u32) gives(@(r === x)) { *x # (_) }",
        ),
        (
            "fn f(p: &P) -> (r: &u32) gives(@(r === p.x)) { return p.x # (_); }",
            "fn f(p: &P) -> (r: &u32) gives(@(r === p.x)) { return &p.x # (_); }",
        ),
        // what a `match` only looks at
        (
            "fn f(o: &O) { match o.s { Option::Some(s) => look(&s), Option::None => {} } }",
            "fn f(o: &O) { match &o.s { Option::Some(s) => look(s), Option::None => {} } }",
        ),
        // a contract reads as today
        (
            "fn f(x: &u32) -> (r: u32) gives(@(r === x)) { x }",
            "fn f(x: &u32) -> (r: u32) gives(@(r === x)) { *x }",
        ),
    ];
    let shared = "
struct P { x: u32 }
struct O { s: Option<P> }
fn part(p: &P) -> &u32 { &p.x }
fn look(p: &P) {}
";
    for (was, is) in cases {
        let (new, said) = moved(&format!("{was}{shared}"));
        assert_eq!(new, format!("{is}{shared}"), "{said:?}");
        let (again, _) = moved(&new);
        assert_eq!(again, new, "it changes once more");
    }
}

/// No text means the same before and after for a tuple of borrows.
#[test]
fn a_tuple_of_borrows_waits_for_the_change() {
    let source = "struct P { x: u32, y: u32 }
fn both(p: &mut P) -> (&mut u32, &mut u32) { (p.x, p.y) }
fn f(p: &mut P) { let (a, b) = &mut both(&mut p); a = 1; b = 2; }
";
    let (new, said) = moved(source);
    assert_eq!(
        said,
        [
            "Result `p.x`, later",
            "Result `p.y`, later",
            "Again `&mut both(&mut p)`, later",
            "Again `&mut p`",
            "Name `a`",
            "Name `b`",
        ]
    );
    assert!(
        new.ends_with("= &mut both(p); *a = 1; *b = 2; }\n"),
        "{new}"
    );
}
