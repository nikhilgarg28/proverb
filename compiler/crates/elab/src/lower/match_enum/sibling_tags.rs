//! Select an arm from the captured tags of several sibling fields. Guards
//! run in source order after the temporary payload views have been released.
use super::*;

#[derive(Clone)]
struct Row<'a> {
    tests: Vec<(usize, ItemId, usize)>,
    arm: Candidate<'a>,
}

// Only split columns constrained by a candidate that can still win. A
// complete unguarded row makes all later rows unreachable on this path.
fn specialize<'a>(
    slots: &[String],
    mut rows: Vec<Row<'a>>,
    checked: &Checked,
    reached: &mut FastSet<u32>,
) -> VariantPath<'a> {
    if let Some(stop) = rows
        .iter()
        .position(|r| r.tests.is_empty() && r.arm.guard.is_none())
    {
        rows.truncate(stop + 1);
    }
    if let Some(&(column, owner, _)) = rows.iter().find_map(|row| row.tests.first()) {
        let paths = (0..checked.sigs.adts[&owner].variants.len())
            .map(|tag| {
                let selected = rows
                    .iter()
                    .filter_map(|row| {
                        let test = row.tests.iter().position(|t| t.0 == column);
                        let mut selected = row.clone();
                        if let Some(i) = test {
                            if selected.tests.remove(i).2 != tag {
                                return None;
                            }
                        }
                        Some(selected)
                    })
                    .collect();
                specialize(slots, selected, checked, reached)
            })
            .collect();
        VariantPath {
            sibling: Some((slots[column].clone(), owner, paths)),
            ..Default::default()
        }
    } else {
        let candidates = rows
            .into_iter()
            .map(|row| {
                reached.insert(row.arm.body.index());
                row.arm
            })
            .collect();
        VariantPath {
            candidates,
            ..Default::default()
        }
    }
}

impl<'a> Lw<'a> {
    pub(super) fn sibling_tag_paths(
        &mut self,
        expr: Node<'a>,
        id: ItemId,
        subject: &Subject,
    ) -> R<Option<Vec<VariantPath<'a>>>> {
        if !matches!(subject, Subject::InspectTags { .. } | Subject::Value(_)) {
            return Ok(None);
        }
        let arms = || expr.children().filter(|n| n.kind() == K::MatchArm);
        let mut first = BTreeMap::new();
        let mut several = false;
        let mut patterns = Vec::new();
        for arm in arms() {
            if arm.child(K::Ident).is_some() {
                return Ok(None);
            }
            let Some(p) = arm_pattern(arm) else {
                return Ok(None);
            };
            let mut tests = Vec::new();
            let outer = if p.kind() == K::WildPat {
                None
            } else {
                let Some((owner, tag)) = self.payload_tag(p) else {
                    return Ok(None);
                };
                if owner != id {
                    return Ok(None);
                }
                for (column, field) in p.children().filter(|n| !n.is_token()).enumerate() {
                    if field.kind() == K::WildPat {
                        continue;
                    }
                    let Some((owner, variant)) = self.payload_tag(field) else {
                        return Ok(None);
                    };
                    if !tag_pattern(field) {
                        return Ok(None);
                    }
                    several |= *first.entry(tag).or_insert(column) != column;
                    tests.push((column, owner, variant));
                }
                Some(tag)
            };
            let nodes = exprs(arm);
            let (guard, body) = match nodes.as_slice() {
                [body] => (None, *body),
                [guard, body] => (Some(*guard), *body),
                _ => return Ok(None),
            };
            patterns.push((
                outer,
                Row {
                    tests,
                    arm: Candidate { guard, body },
                },
            ));
        }
        if !several {
            return Ok(None);
        }
        let adt = &self.checked.sigs.adts[&id];
        let mut reached = FastSet::default();
        let mut paths = Vec::new();
        for (index, variant) in adt.variants.iter().enumerate() {
            let rows: Vec<_> = patterns
                .iter()
                .filter(|(tag, _)| tag.is_none_or(|t| t == index))
                .map(|(_, row)| row.clone())
                .collect();
            let slots = if matches!(subject, Subject::Value(_))
                || rows.iter().any(|row| !row.tests.is_empty())
            {
                self.payload_slots(variant.payload.len())
            } else {
                Vec::new()
            };
            let mut path = specialize(&slots, rows, self.checked, &mut reached);
            if path.sibling.is_some() || matches!(subject, Subject::Value(_)) {
                path.binds = slots;
            }
            paths.push(path);
        }
        for (arm, (_, row)) in arms().zip(patterns) {
            if !reached.contains(&row.arm.body.index()) {
                reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &[arm])?;
            }
        }
        Ok(Some(paths))
    }
}
