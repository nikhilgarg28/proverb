//! Only change terminal punctuation in comma-separated lists understood by
//! the parser. In particular, (x,) and (x) have distinct syntax.
use proverb_syntax::{Kind::*, Node};

/// Index of the closing delimiter and optional trailing comma. Exclude
/// singleton tuples, empty lists and forms with bespoke argument grammars.
pub fn list_tail(n: Node<'_>) -> Option<(u32, Option<u32>)> {
    match n.kind() {
        Args | ValueArgs | Params | NamedRet | Needs | Gives | NamedPerms | FieldList
        | TupleFieldList | VariantList | ImportList | ArrayExpr | StructExpr | StructPat
        | MatchExpr | GenericArgs | Generics | TupleExpr | TupleType | TuplePat
        | TupleStructPat | SlicePat | WitnessPat | PermBinds | AsmInputs => {}
        _ => return None,
    }
    let mut previous = None;
    let mut count = 0;
    for child in n.children() {
        let k = child.kind();
        if child.end_index() == n.end_index() && matches!(k, RParen | RBracket | RBrace | Gt | Pipe)
        {
            let last: Node<'_> = previous?;
            let comma = (last.kind() == Comma).then(|| last.index());
            // A splice of complete arms supplies its own separators.
            // A comma after it would start an empty arm.
            if n.kind() == MatchExpr && !matches!(last.kind(), MatchArm | Comma) {
                return None;
            }
            if matches!(last.kind(), LParen | LBrace | LBracket | Lt | Pipe)
                || (matches!(n.kind(), TupleExpr | TupleType | TuplePat)
                    && count == usize::from(comma.is_some()))
            {
                return None;
            }
            return Some((child.index(), comma));
        }
        count += usize::from(k == Comma);
        previous = Some(child);
    }
    None
}
