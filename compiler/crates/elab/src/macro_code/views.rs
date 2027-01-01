//! Observe immutable generated records before publication. Only checked
//! record and field constructors carry layouts. A field list is visited
//! in the same order and with the same graph constraints as at placement.
use super::{DeclarationOp, initializers::graph_constructor};
use proverb_eval::expressions::{Application, Name, RecordViews};
use proverb_typed::place::{Piece, Sequence};
use std::{ops::Range, sync::Arc};

struct Member {
    name: Option<Arc<Name>>,
    // None for a field. An empty record still has a layout.
    layout: Option<Vec<Option<Arc<Name>>>>,
    choices: usize,
    linear: bool,
}

pub(super) struct Layouts {
    sequences: Range<usize>,
    members: Vec<Option<Member>>,
}

impl Layouts {
    pub(super) fn new(sequences: Range<usize>, ops: &[DeclarationOp]) -> Self {
        let members = ops
            .iter()
            .map(|op| {
                let DeclarationOp::Member {
                    name,
                    lists,
                    field,
                    layout,
                    choices,
                    linear,
                    ..
                } = op
                else {
                    return None;
                };
                (*lists || *field).then(|| Member {
                    name: name.as_ref().map(|n| Name::literal(n.to_string())),
                    layout: lists.then(|| {
                        layout
                            .iter()
                            .map(|n| n.clone().map(Name::literal))
                            .collect()
                    }),
                    choices: *choices,
                    linear: *linear,
                })
            })
            .collect();
        Self { sequences, members }
    }

    fn get(&self, op: usize) -> Option<&Member> {
        self.members
            .get(op.checked_sub(self.sequences.end)?)?
            .as_ref()
    }
}

impl Member {
    fn read<'a>(
        &self,
        inputs: u32,
        graph: &[Application],
        args: &'a [u32],
    ) -> Option<(Arc<Name>, &'a [u32])> {
        let (name, args) = if let Some(n) = &self.name {
            (n, args)
        } else {
            let (h, args) = args.split_first()?;
            let Application::Text(label) = graph.get(h.checked_sub(inputs)? as usize)? else {
                return None;
            };
            (label, args)
        };
        Some((name.clone(), args.get(self.choices..)?))
    }
}

impl RecordViews for Layouts {
    fn discardable(&self, template: u32) -> bool {
        self.get(template as usize)
            .is_some_and(|m| m.layout.is_some() && !m.linear)
    }
    fn fixed_cost(&self, template: u32) -> u64 {
        self.get(template as usize)
            .and_then(|m| m.layout.as_ref())
            .map_or(0, |l| l.len() as u64 + 1)
    }

    fn describe(
        &self,
        inputs: u32,
        graph: &[Application],
        record: u32,
        budget: u64,
        fields: bool,
    ) -> Option<(Arc<Name>, Vec<Arc<Name>>)> {
        let (op, args) = graph_constructor(inputs, graph, record)?;
        let member = self.get(op)?;
        let layout = member.layout.as_ref()?;
        let (name, args) = member.read(inputs, graph, args)?;
        let mut labels = Vec::new();
        if !fields {
            return Some((name, labels));
        }
        let mut remaining = usize::try_from(budget).unwrap_or(usize::MAX);
        let mut lists = args.iter();
        for entry in layout {
            if let Some(label) = entry {
                labels.push(label.clone());
                continue;
            }
            let mut pending = Sequence::new(*lists.next()?);
            while let Some(label) = pending
                .next_piece(&mut remaining, |h| {
                    let (op, args) = graph_constructor(inputs, graph, h)?;
                    if self.sequences.contains(&op) {
                        return match (op - self.sequences.start, args) {
                            (0, []) => Some(Piece::Empty),
                            (1, [left, right]) => Some(Piece::Append(*left, *right)),
                            _ => None,
                        };
                    }
                    let field = self.get(op)?;
                    if field.layout.is_some() {
                        return None;
                    }
                    Some(Piece::One(field.read(inputs, graph, args)?.0))
                })
                .ok()?
            {
                labels.push(label);
            }
        }
        lists.next().is_none().then_some((name, labels))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spliced_fields_consume_budget_per_occurrence_and_keep_identity() {
        let record = Member {
            name: Some(Name::literal("R".into())),
            layout: Some(vec![Some(Name::literal("a".into())), None]),
            choices: 0,
            linear: true,
        };
        let field = Member {
            name: None,
            layout: None,
            choices: 0,
            linear: false,
        };
        let layouts = Layouts {
            sequences: 0..2,
            members: vec![Some(record), Some(field)],
        };
        let quote = |template, parts: &[u32]| Application::Quote {
            template,
            splices: parts.into(),
        };
        let graph = [
            Application::Text(Name::literal("b".into())),
            quote(3, &[0]),
            quote(1, &[1, 1]),
            quote(2, &[2]),
            quote(2, &[3]),
            quote(1, &[5, 5]),
            quote(2, &[5]),
        ];
        assert_eq!(layouts.fixed_cost(2), 3);
        assert!(!layouts.discardable(2));
        let (_, labels) = layouts.describe(0, &graph, 3, 3, true).unwrap();
        assert_eq!(
            labels.iter().map(|n| n.as_str()).collect::<Vec<_>>(),
            ["a", "b", "b"]
        );
        assert!(layouts.describe(0, &graph, 3, 2, true).is_none());
        assert!(layouts.describe(0, &graph, 4, 99, true).is_none());
        assert!(layouts.describe(0, &graph, 6, 99, true).is_none());
        assert!(layouts.describe(0, &graph, 1, 99, false).is_none());
    }
}
