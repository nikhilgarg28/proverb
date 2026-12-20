//! Experimental receiver planning for RFC 0092. Lookup produces a candidate
//! with evidence. Argument checking and permission discharge happen only
//! after selection. This module does not manufacture a handle or a key.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tier {
    Ordinary,
    Shared,
    Exclusive,
}

/// Probe the original receiver at each tier. An ordinary probe includes
/// dereferencing. A lending probe uses the corresponding accessor and does
/// ordinary lookup on its inside type, with lending disabled. Only a miss
/// advances the search. In particular ambiguity must be returned as Err.
pub fn select<T, E>(
    writable: bool,
    mut probe: impl FnMut(Tier) -> Result<Option<T>, E>,
) -> Result<Option<(Tier, T)>, E> {
    for tier in [Tier::Ordinary, Tier::Shared, Tier::Exclusive] {
        if tier == Tier::Exclusive && !writable {
            break;
        }
        if let Some(candidate) = probe(tier)? {
            return Ok(Some((tier, candidate)));
        }
    }
    Ok(None)
}

/// Summary of one typed consumer on the path to the enclosing boundary.
/// Include the continuation of a pattern or loop head in its consumer.
#[derive(Clone, Copy, Debug, Default)]
pub struct Consumer {
    pub result_mentions_key: bool,
    pub pending_place: bool,
    pub pending_evidence: bool,
    pub live_dependent_binding: bool,
    pub cleanup_pending: bool,
    pub stored_outside_scope: bool,
}

/// Return the first consumer after which the key can leave scope. The input
/// stops at the statement, branch or closure boundary. A store outside the
/// scope is immediately illegal even if a later expression overwrites it.
pub fn extent(path: impl IntoIterator<Item = Consumer>) -> Option<usize> {
    for (index, c) in path.into_iter().enumerate() {
        if c.stored_outside_scope {
            return None;
        }
        if !(c.result_mentions_key
            || c.pending_place
            || c.pending_evidence
            || c.live_dependent_binding
            || c.cleanup_pending)
        {
            return Some(index);
        }
    }
    None
}

/// Reuse the inside type already selected for explicit shared scopes.
/// A by-place result needs a longer consumer extent, so it is excluded
/// until place and cleanup dependencies can be tracked together.
pub(crate) fn shared_methods(
    sigs: &crate::Sigs,
    inside: Option<proverb_resolve::ItemId>,
) -> impl Iterator<Item = &crate::FnSig> {
    inside
        .into_iter()
        .flat_map(|id| sigs.impls_of.get(&id))
        .flatten()
        .map(|i| &sigs.impls[i.0 as usize])
        .filter(|imp| imp.interface.is_none())
        .flat_map(|imp| &imp.methods)
        .map(|id| &sigs.fns[id.0 as usize])
        .filter(|f| !f.logic && !f.erase && f.receiver.is_some() && f.ret_mode == crate::Mode::Val)
}

#[cfg(test)]
mod tests {
    use super::{Consumer, Tier::*, extent, select};

    #[test]
    fn stops_at_the_first_match_or_error() {
        for writable in [false, true] {
            for winner in [Ordinary, Shared, Exclusive] {
                let mut probes = Vec::new();
                let selected = select(writable, |tier| {
                    probes.push(tier);
                    Ok::<_, ()>((tier == winner).then_some(17))
                });
                let allowed = writable || winner != Exclusive;
                assert_eq!(selected, Ok(allowed.then_some((winner, 17))));
                assert_eq!(probes.last(), Some(if allowed { &winner } else { &Shared }));
            }
        }
        let ambiguous = select(true, |tier| match tier {
            Ordinary => Ok(None::<()>),
            Shared => Err("ambiguous"),
            Exclusive => panic!("retried after ambiguity"),
        });
        assert_eq!(ambiguous, Err("ambiguous"));
    }

    #[test]
    fn close_after_the_last_dependency_and_before_the_next_operand() {
        let done = Consumer::default();
        let item = Consumer {
            result_mentions_key: true,
            ..done
        };
        let write = Consumer {
            pending_place: true,
            ..done
        };
        let escaped = Consumer {
            stored_outside_scope: true,
            ..done
        };
        assert_eq!(extent([item, write, done, escaped]), Some(2));
        assert_eq!(extent([item, escaped, done]), None);
        for pending in [
            item,
            write,
            Consumer {
                pending_evidence: true,
                ..done
            },
            Consumer {
                live_dependent_binding: true,
                ..done
            },
            Consumer {
                cleanup_pending: true,
                ..done
            },
        ] {
            assert_eq!(extent([pending]), None);
            assert_eq!(extent([pending, done]), Some(1));
        }
    }
}
