//! Const arguments (`types.arg.const`): the number that one stands for,
//! worked out from the constant expression written for it (`const.eval`).
//! An array's length is one too.

use crate::arithmetic::{self, Stop};
use crate::codes;
use crate::constants::{self, ConstCx, NoValue, Query, Spot};
use crate::items::{Generic, Reader, last_segment, std_name};
use crate::ty::{IntTy, Kind};
use proverb_resolve::names::Standing;
use proverb_resolve::{Def, FileId, ItemKind, LocalKind};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

/// Why a written const argument stands for no number.
pub(crate) enum NoCount {
    /// Another argument is wanted here: the error to report.
    Wrong(Box<Diagnostic>),
    /// This stage does not work the expression out. The typed tree refuses
    /// it, since no type says which number it is.
    Open,
}

/// What a const argument stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Count {
    Number(u64),
    /// the const parameter at this position among those in scope
    Param(u32),
}

impl Count {
    /// How a type holds it.
    pub(crate) fn kind(self) -> Kind {
        match self {
            Count::Number(n) => Kind::Numeral(n),
            Count::Param(i) => Kind::Param(i),
        }
    }
}

/// The expression `n` holds in parentheses, or in a block that is only it.
pub(crate) fn sole(mut n: Node<'_>) -> Node<'_> {
    while matches!(n.kind(), K::Block | K::ExprStmt | K::ParenExpr) && n.child(K::Semi).is_none() {
        let mut parts = n.children().filter(|c| !c.is_token());
        match (parts.next(), parts.next()) {
            (Some(only), None) => n = only,
            _ => break,
        }
    }
    n
}

/// Read the const argument `n`: a const parameter of `scope` by its name,
/// `N` or `{ N }`, or a constant expression of type `usize`.
pub(crate) fn read(
    cx: ConstCx<'_, '_>,
    scope: &[Generic],
    file: FileId,
    n: Node<'_>,
) -> Result<Count, NoCount> {
    let only = sole(n);
    if let Some(i) = crate::values::parameter(cx, scope, file, n) {
        return if scope[i].counts {
            Ok(Count::Param(i as u32))
        } else {
            Err(mismatch(only, "a const parameter of another type"))
        };
    }
    (Evaluator { cx, file }.value(only)).map(Count::Number)
}

impl ConstCx<'_, '_> {
    /// Why the const argument `n` of the file `own` has no value.
    pub(crate) fn why(self, own: FileId, n: Node<'_>, why: NoValue) -> NoCount {
        let within = |file: FileId, at: Span| {
            file == own && n.span().start <= at.start && at.end <= n.span().end
        };
        match why {
            NoValue::Stops(file, d) | NoValue::NotConstant(file, d)
                if within(file, d.primary.span) =>
            {
                NoCount::Wrong(d)
            }
            // a circle without a constant, at the type in it that is
            // declared first
            NoValue::Circle(path) if path.iter().all(|s| matches!(s, Spot::Size(_))) => {
                match constants::circle(self.reader, &path) {
                    Some((file, d)) if self.declares(own, file, d.primary.span, n) => {
                        NoCount::Wrong(Box::new(d))
                    }
                    _ => NoCount::Open,
                }
            }
            // what is wrong with a constant is reported at its declaration
            _ => NoCount::Open,
        }
    }

    /// Whether `n` is written in the declaration of the type whose name is
    /// at `name` in `file`.
    fn declares(self, own: FileId, file: FileId, name: Span, n: Node<'_>) -> bool {
        file == own
            && std::iter::successors(n.parent(), |n| n.parent())
                .any(|decl| decl.child(K::Ident).is_some_and(|n| n.span() == name))
    }
}

struct Evaluator<'a, 'r> {
    cx: ConstCx<'a, 'r>,
    file: FileId,
}

impl Evaluator<'_, '_> {
    fn value(&self, n: Node<'_>) -> Result<u64, NoCount> {
        let n = sole(n);
        match n.kind() {
            K::Lit => self.literal(n),
            K::PathExpr | K::PathType => self.name(n),
            K::QualifiedExpr => self.member(n),
            K::BinExpr => self.operator(n),
            K::FieldExpr | K::IndexExpr | K::MethodCall => self.read(n),
            K::CallExpr if constants::query(self.cx.reader, self.file, n).is_some() => {
                self.constant(n)
            }
            K::CallExpr => Err(match constants::size_call(self.cx.reader, self.file, n) {
                Some((query, types)) if types.len() != 1 => {
                    wrong(type_arguments(n, query, types.len()))
                }
                _ => NoCount::Open,
            }),
            k if k.is_type_node() => Err(self.not_a_value(n, "is a type")),
            _ => Err(NoCount::Open),
        }
    }

    fn literal(&self, n: Node<'_>) -> Result<u64, NoCount> {
        let text = self.cx.reader.text(self.file);
        let Some(token) = n.child(K::Int) else {
            let found = match n
                .children()
                .find(|c| c.kind() != K::Minus)
                .map(|c| c.kind())
            {
                Some(K::True | K::False) => "a `bool`",
                Some(K::Char) => "a `char`",
                Some(K::Str) => "a `str`",
                _ => "another literal",
            };
            return Err(mismatch(n, found));
        };
        let Some((value, suffix)) = crate::check::int_value(token.text(text)) else {
            return Err(NoCount::Open);
        };
        match suffix {
            None | Some(crate::check::Suffix::Int(IntTy::Usize)) => {}
            Some(crate::check::Suffix::Int(t)) => {
                return Err(mismatch(n, &format!("`{}`", t.name())));
            }
            Some(crate::check::Suffix::Float(bits)) => {
                return Err(mismatch(n, &format!("`f{bits}`")));
            }
        }
        if n.child(K::Minus).is_some() {
            return Err(self.none(n, Stop::LessThanZero));
        }
        self.fits(n, Some(value))
    }

    /// A constant by its name.
    fn name(&self, n: Node<'_>) -> Result<u64, NoCount> {
        let Some(last) = last_segment(n) else {
            return Err(NoCount::Open);
        };
        let def = self.cx.reader.def(self.file, last.index());
        let id = match def {
            Some(Def::Item(id)) => id,
            Some(Def::Local(l)) if l.kind == LocalKind::Generic => {
                return Err(if is_const(self.cx.reader, self.file, l.decl) {
                    computed(n.text(self.cx.reader.text(self.file)), n)
                } else {
                    self.not_a_value(n, "is a type parameter")
                });
            }
            Some(Def::SelfType) => return Err(self.not_a_value(n, "is a type")),
            Some(Def::Builtin(_)) => {
                return Err(match std_name(def) {
                    Some((_, Standing::Trait, _)) => self.not_a_value(n, "is a trait"),
                    _ => self.not_a_value(n, "is a type"),
                });
            }
            // an implementation's constant, `Page::SIZE`
            Some(Def::Member) => return self.member(n),
            _ => return Err(NoCount::Open),
        };
        let item = self.cx.reader.item(id);
        match item.kind {
            ItemKind::Const => {}
            ItemKind::Struct
            | ItemKind::Enum
            | ItemKind::Union
            | ItemKind::Type
            | ItemKind::Interface => {
                return Err(self.not_a_value(n, &format!("is a {}", item.kind.noun())));
            }
            _ => return Err(NoCount::Open),
        }
        self.constant(n)
    }

    /// A constant of a type, `Page::SIZE` or `<Page as Block>::SIZE`.
    fn member(&self, n: Node<'_>) -> Result<u64, NoCount> {
        let named = self.cx.names_member(self.file, n);
        named.map_err(|e| self.why(n, e))?;
        self.constant(n)
    }

    /// A field, an element or the length of a constant.
    fn read(&self, n: Node<'_>) -> Result<u64, NoCount> {
        let at = (self.file, n);
        for index in constants::reads(self.cx, at).map_err(|e| self.why(n, e))? {
            self.value(index)?;
        }
        self.constant(n)
    }

    /// The value that `n` reads from a constant.
    fn constant(&self, n: Node<'_>) -> Result<u64, NoCount> {
        match constants::count(self.cx, (self.file, n)) {
            Ok(constants::Count::Number(n)) => Ok(n),
            Ok(constants::Count::Of(found)) => Err(mismatch(n, &found)),
            Err(why) => Err(self.why(n, why)),
        }
    }

    fn why(&self, n: Node<'_>, why: NoValue) -> NoCount {
        self.cx.why(self.file, n, why)
    }

    /// An integer operator on two constant expressions. The result is what
    /// the program would compute, and where it would stop there is none.
    fn operator(&self, n: Node<'_>) -> Result<u64, NoCount> {
        let mut parts = n.children().filter(|c| !c.is_token());
        let (Some(left), Some(right)) = (parts.next(), parts.next()) else {
            return Err(NoCount::Open);
        };
        let text = self.cx.reader.text(self.file);
        let operator: String = n
            .children()
            .filter(|c| c.is_token())
            .map(|c| c.text(text))
            .collect();
        let shift = matches!(operator.as_str(), "<<" | ">>");
        let a = self.value(left)?;
        let b = self.value(right).map_err(|e| match e {
            // a shift's count is of any unsigned type (`ops.int.bits`)
            NoCount::Wrong(d) if shift && d.code == codes::MISMATCH => NoCount::Open,
            e => e,
        })?;
        match arithmetic::binary(&operator, IntTy::Usize, self.cx.target, a.into(), b.into()) {
            Some(Ok(v)) => u64::try_from(v).map_err(|_| NoCount::Open),
            Some(Err(why)) => Err(wrong(arithmetic::no_result(
                &format!("{a} {operator} {b}"),
                n.span(),
                IntTy::Usize,
                self.cx.target,
                why,
            ))),
            None => Err(NoCount::Open),
        }
    }

    /// `value` if it is a `usize`; `None` is one that is far too large.
    fn fits(&self, n: Node<'_>, value: Option<u128>) -> Result<u64, NoCount> {
        value
            .filter(|&v| v <= IntTy::Usize.max(self.cx.target))
            .and_then(|v| u64::try_from(v).ok())
            .ok_or_else(|| self.none(n, Stop::OutOfRange))
    }

    fn none(&self, n: Node<'_>, why: Stop) -> NoCount {
        let written = n.text(self.cx.reader.text(self.file));
        wrong(arithmetic::no_value(
            written,
            n.span(),
            IntTy::Usize,
            self.cx.target,
            why,
        ))
    }

    fn not_a_value(&self, n: Node<'_>, what: &str) -> NoCount {
        let written = n.text(self.cx.reader.text(self.file));
        wrong(
            Diagnostic::new(
                codes::NOT_A_VALUE,
                format!("`{written}` {what}, where a `usize` value is needed"),
                n.span(),
                "not a value".to_string(),
            )
            .help("write a number, a constant or the name of a const parameter"),
        )
    }
}

/// Whether the generic parameter whose name is the node `decl` is a const one.
pub(crate) fn is_const(reader: &Reader<'_>, file: FileId, decl: u32) -> bool {
    // a parameter's node comes before its name
    let mut kinds = (0..decl).rev().map(|i| reader.node(file, i).kind());
    kinds.find(|k| matches!(k, K::ConstParam | K::GenericParam)) == Some(K::ConstParam)
}

/// `N + 1`: no type computes with the const parameter `name`, written at `n`
/// (`types.arg.const`).
pub(crate) fn computed(name: &str, n: Node<'_>) -> NoCount {
    wrong(
        Diagnostic::new(
            codes::COMPUTED_CONST_ARGUMENT,
            format!("cannot compute with the const parameter `{name}` in a type"),
            n.span(),
            format!("`{name}` has no value here"),
        )
        .note(format!(
            "a const argument is `{name}` alone or an expression without const parameters, so that whether two types are equal never depends on arithmetic"
        ))
        .help(format!(
            "declare another const parameter for the result, as in `const M: usize`, and state how it depends on `{name}` in `needs`"
        )),
    )
}

fn wrong(d: Diagnostic) -> NoCount {
    NoCount::Wrong(Box::new(d))
}

/// The error of a call `n` of `size_of` or `align_of` that names `given`
/// types, where one is asked for.
fn type_arguments(n: Node<'_>, query: Query, given: usize) -> Diagnostic {
    let name = query.name();
    if given == 0 {
        return Diagnostic::new(
            codes::UNDETERMINED_TYPE,
            format!("nothing says which type `T` is in this call of `{name}`"),
            n.span(),
            "a type argument is not known",
        )
        .help(format!("write the type in the call, as in `{name}<..>`"));
    }
    Diagnostic::new(
        codes::WRONG_COUNT,
        format!("`{name}` takes 1 generic argument, and {given} are given"),
        n.span(),
        format!("{given} given"),
    )
    .help("write one type between `<` and `>`")
}

fn mismatch(n: Node<'_>, found: &str) -> NoCount {
    wrong(Diagnostic::new(
        codes::MISMATCH,
        format!("expected `usize`, found {found}"),
        n.span(),
        format!("this is {found}"),
    ))
}
