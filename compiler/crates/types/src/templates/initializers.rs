//! The directly quoted initializer grammar. Only this grammar knows the
//! structure of a field projection. Looping, selection and the values of
//! every splice belong to the ordinary computation around the quotation.
use proverb_syntax::{Kind as K, Node};

#[derive(Clone, Copy)]
pub(crate) enum Operand {
    Field,
    Variable,
    Sequence,
}

/// A postorder walk. Each operation consumes its operands in source order.
/// Repeated splices are independent evaluations.
#[derive(Clone, Copy)]
pub(crate) enum Part {
    Hole(Operand),
    Receiver,
    Project,
    Expression,
    Initialize,
    Append,
    Empty,
}

/// A single sequence splice supplies all fields of a struct literal.
pub(crate) fn sequence(literal: Node<'_>) -> Option<Node<'_>> {
    if literal.kind() != K::StructExpr
        || literal.child(K::DotDot).is_some()
        || literal.children().filter(|n| !n.is_token()).count() != 2
    {
        return None;
    }
    if let Some(fill) = literal.child(K::Splice) {
        return Some(fill);
    }
    let field = literal.child(K::FieldInit)?;
    if field.child(K::Colon).is_some() || field.children().filter(|n| !n.is_token()).count() != 1 {
        return None;
    }
    field.child(K::Splice)
}

pub(crate) fn visit<'a>(
    quote: Node<'a>,
    mut emit: impl FnMut(Node<'a>, Part),
) -> Result<(), Node<'a>> {
    let mut count = 0;
    for entry in quote.children().filter(|c| !c.is_token()) {
        if entry.kind() != K::FieldInit {
            return Err(entry);
        }
        let mut fields = entry.children().filter(|c| !c.is_token());
        let label = fields
            .next()
            .filter(|n| n.kind() == K::Splice)
            .ok_or(entry)?;
        if entry.child(K::Colon).is_none() {
            emit(label, Part::Hole(Operand::Sequence));
        } else {
            emit(label, Part::Hole(Operand::Field));
            let value = fields.next().ok_or(entry)?;
            if value.kind() != K::FieldExpr || value.child(K::Splice).is_none() {
                emit(entry, Part::Expression);
            } else {
                let mut operands = value.children().filter(|c| !c.is_token());
                for role in [Operand::Variable, Operand::Field] {
                    let operand = operands.next().ok_or(value)?;
                    match (role, operand.kind()) {
                        (_, K::Splice) => emit(operand, Part::Hole(role)),
                        (Operand::Variable, K::PathExpr) => emit(operand, Part::Receiver),
                        _ => return Err(operand),
                    }
                }
                if operands.next().is_some() {
                    return Err(value);
                }
                emit(value, Part::Project);
            }
            emit(entry, Part::Initialize);
        }
        if fields.next().is_some() {
            return Err(entry);
        }
        if count > 0 {
            emit(entry, Part::Append)
        }
        count += 1;
    }
    if count == 0 {
        emit(quote, Part::Empty)
    }
    Ok(())
}
