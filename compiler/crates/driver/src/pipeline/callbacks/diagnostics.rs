//! Report invalid capture lists on the user's literal, before replacing
//! it with a record. Place overlap and moves still go through Core.
use super::{K, Node};
use proverb_resolve::{
    Def, FileId, Resolved,
    captures::{self, Error, Mode},
};
use proverb_syntax::Diagnostic;
use proverb_types::{Body, Checked, codes};

pub(crate) fn validate(resolved: &mut Resolved, checked: &Checked, first: usize) {
    for (f, body) in checked.sigs.fns.iter().zip(&checked.bodies) {
        let Some(body) = body else { continue };
        if (f.file.0 as usize) < first || f.logic || f.erase {
            continue;
        }
        let tree = &resolved.world.file(f.file).parsed.tree;
        let mut literals = Vec::new();
        for (&at, call) in &body.calls {
            let Some(args) = tree.node(at).child(K::Args) else {
                continue;
            };
            let target = &checked.sigs.fns[call.function.0 as usize];
            if target.logic || target.erase {
                continue;
            }
            for c in args.children().filter(|n| n.kind() == K::ClosureExpr) {
                let stored = call
                    .callback_inputs
                    .iter()
                    .any(|(_, lit, _)| *lit == c.index());
                literals.push((c, stored));
            }
        }
        let owner = tree.node(f.node);
        for i in f.node..owner.end_index() {
            let n = tree.node(i);
            if n.kind() == K::LetStmt
                && let Some(c) = n.child(K::ClosureExpr)
                && n.child(K::IdentPat)
                    .and_then(|p| p.child(K::Ident))
                    .is_some_and(|id| body.locals.contains_key(&id.index()))
            {
                let stored = c
                    .child(K::CaptureList)
                    .is_some_and(|list| list.children().any(|e| e.child(K::Amp).is_some()))
                    && super::local::sites(resolved, checked, f, body, n)
                        .is_some_and(|s| s.escapes);
                literals.push((c, stored));
            }
        }
        literals.sort_by_key(|(n, _)| n.index());
        for (literal, stored) in literals {
            if let Some(d) = diagnose(resolved, f.file, body, literal, stored) {
                resolved.files[f.file.0 as usize].diags.push(d);
            }
        }
    }
}

fn diagnose(
    r: &Resolved,
    file: FileId,
    body: &Body,
    literal: Node<'_>,
    stored: bool,
) -> Option<Diagnostic> {
    let source = r.world.file(file);
    let tree = &source.parsed.tree;
    let src = &source.text;
    let inside = literal.index()..literal.end_index();
    let params = literal.child(K::Params)?;
    let names = params
        .children()
        .filter_map(|p| p.child(K::IdentPat)?.child(K::Ident))
        .map(|n| n.text(src))
        .collect::<Vec<_>>();
    let reads = r.files[file.0 as usize]
        .uses
        .iter()
        .filter_map(|u| match u.def {
            Def::Local(l)
                if inside.contains(&u.at)
                    && !inside.contains(&l.decl)
                    && body.locals.contains_key(&l.decl) =>
            {
                Some((u.at, l.decl))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let entries = captures::resolve(
        literal,
        src,
        |name| {
            let (_, id) = reads
                .iter()
                .find(|(at, _)| *at < params.index() && tree.node(*at).text(src) == name)?;
            Some((*id, body.locals.get(id)?.mutable))
        },
        |name| names.contains(&name),
        reads.iter().copied(),
    );
    let error = |code, at, msg: &str, label: &str, help: &str| {
        let n = tree.node(at);
        Some(
            Diagnostic::new(code, format!("{} `{}`", msg, n.text(src)), n.span(), label).help(help),
        )
    };
    let entries = match entries {
        Err(Error::Duplicate(at)) => {
            return error(
                codes::WRONG_MODE,
                at,
                "duplicate capture of",
                "already listed",
                "List each binding once.",
            );
        }
        Err(Error::ParameterConflict(at)) => {
            return error(
                codes::WRONG_MODE,
                at,
                "a closure parameter has the same name as capture",
                "conflicting names",
                "Rename the parameter.",
            );
        }
        Err(Error::UnlistedRead(at)) => {
            return error(
                codes::NOT_A_VALUE,
                at,
                "this closure has not captured",
                "used here",
                "List the binding in the capture list before the parameter bars. Use an owned capture for a stored callback.",
            );
        }
        Err(Error::ImmutablePlace(at)) => {
            return error(
                codes::NOT_MUTABLE,
                at,
                "cannot borrow this immutable binding exclusively",
                "exclusive capture",
                "Declare the binding mutable or capture it by shared borrow.",
            );
        }
        Err(_) => return None,
        Ok(entries) => entries,
    };
    for entry in entries {
        if stored && matches!(entry.mode, Mode::Shared | Mode::Exclusive) {
            return error(
                codes::BORROW_AS_VALUE,
                entry.token,
                "a stored callback cannot keep a borrowed capture of",
                "this loan cannot become a field",
                "Use an owned capture or pass the literal to a closure-typed parameter for an immediate call.",
            );
        }
        if !matches!(entry.mode, Mode::Owned | Mode::Shared) {
            continue;
        }
        for i in inside.clone() {
            let n = tree.node(i);
            if n.kind() != K::AssignExpr {
                continue;
            }
            let lhs = n.children().next()?;
            if lhs.kind() != K::PathExpr {
                continue;
            }
            if let Some(&(at, _)) = reads.iter().find(|(at, id)| {
                *id == entry.declaration && (lhs.index()..lhs.end_index()).contains(at)
            }) {
                return if entry.mode == Mode::Shared {
                    error(
                        codes::NOT_MUTABLE,
                        at,
                        "cannot assign through a shared borrow of",
                        "shared capture",
                        "Use an exclusive capture to update the original binding.",
                    )
                } else {
                    error(
                        codes::NOT_MUTABLE,
                        at,
                        "cannot assign to immutable capture",
                        "immutable capture",
                        "Use a mut capture to update private state.",
                    )
                };
            }
        }
    }
    None
}
