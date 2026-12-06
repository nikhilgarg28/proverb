//! Select an arm from the captured tags of several sibling fields. Guards
//! run in source order after the temporary payload views have been released.
use super::*;

#[derive(Clone)]
struct Row<'a> {
    tests: Vec<(String, Node<'a>)>,
    arm: Candidate<'a>,
}

impl<'a> Lw<'a> {
    fn tag_tree(&self, pattern: Node<'a>) -> bool {
        pattern.kind() == K::WildPat
            || (self.pattern_test(pattern).is_some()
                && pattern
                    .children()
                    .filter(|n| !n.is_token())
                    .all(|n| self.tag_tree(n)))
    }

    // A row constrains the slots bound by earlier case splits. Open a
    // nested payload only after its enclosing constructor has matched.
    fn specialize_tags(
        &mut self,
        mut rows: Vec<Row<'a>>,
        reached: &mut FastSet<u32>,
    ) -> VariantPath<'a> {
        if let Some(stop) = rows
            .iter()
            .position(|r| r.tests.is_empty() && r.arm.guard.is_none())
        {
            rows.truncate(stop + 1);
        }
        let Some((slot, pattern)) = rows.iter().find_map(|r| r.tests.first()).cloned() else {
            let candidates = rows
                .into_iter()
                .map(|row| {
                    reached.insert(row.arm.body.index());
                    row.arm
                })
                .collect();
            return VariantPath {
                candidates,
                ..Default::default()
            };
        };
        let (owner, _) = self
            .pattern_test(pattern)
            .expect("validated constructor pattern");
        let mut paths = Vec::new();
        let count = match owner {
            Discriminant::Enum(id) => self.checked.sigs.adts[&id].variants.len(),
            Discriminant::Bool => 2,
        };
        for tag in 0..count {
            let mut binds = Vec::new();
            let mut selected = Vec::new();
            for row in &rows {
                let mut row = row.clone();
                if let Some(test) = row.tests.iter().position(|(name, _)| name == &slot) {
                    let (_, pattern) = row.tests.remove(test);
                    if self.pattern_test(pattern) != Some((owner, tag)) {
                        continue;
                    }
                    for (i, field) in pattern.children().filter(|c| !c.is_token()).enumerate() {
                        if field.kind() == K::WildPat {
                            continue;
                        }
                        if binds.is_empty() {
                            let Discriminant::Enum(id) = owner else {
                                unreachable!("Boolean pattern with fields")
                            };
                            binds = self.payload_slots(
                                self.checked.sigs.adts[&id].variants[tag].payload.len(),
                            );
                        }
                        row.tests.push((binds[i].clone(), field));
                    }
                }
                selected.push(row);
            }
            let mut path = self.specialize_tags(selected, reached);
            if path.sibling.is_some() {
                path.binds = binds;
            }
            paths.push(path);
        }
        VariantPath {
            sibling: Some((slot, owner, paths)),
            ..Default::default()
        }
    }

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
                    if !self.tag_tree(field) {
                        return Ok(None);
                    }
                    several |= field.kind() == K::LitPat || !tag_pattern(field);
                    several |= *first.entry(tag).or_insert(column) != column;
                    tests.push((column, field));
                }
                Some(tag)
            };
            let nodes = exprs(arm);
            let (guard, body) = match nodes.as_slice() {
                [body] => (None, *body),
                [guard, body] => (Some(*guard), *body),
                _ => return Ok(None),
            };
            patterns.push((outer, (tests, Candidate::new(guard, body))));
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
                || rows.iter().any(|(tests, _)| !tests.is_empty())
            {
                self.payload_slots(variant.payload.len())
            } else {
                Vec::new()
            };
            let rows = rows
                .into_iter()
                .map(|(tests, arm)| Row {
                    tests: tests
                        .into_iter()
                        .map(|(i, p)| (slots[i].clone(), p))
                        .collect(),
                    arm,
                })
                .collect();
            let mut path = self.specialize_tags(rows, &mut reached);
            if path.sibling.is_some() || matches!(subject, Subject::Value(_)) {
                path.binds = slots;
            }
            paths.push(path);
        }
        for (arm, (_, (_, candidate))) in arms().zip(patterns) {
            if !reached.contains(&candidate.body.index()) {
                reject_unvisited_proofs(self.resolved, self.checked, self.body, self.file, &[arm])?;
            }
        }
        Ok(Some(paths))
    }
}
