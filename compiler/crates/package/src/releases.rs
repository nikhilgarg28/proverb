use semver::{Version, VersionReq};
use std::collections::{BTreeMap, BTreeSet};

/// One edge's demands for releases of an already resolved source family.
pub struct Demand<'a> {
    pub version: &'a VersionReq,
    pub features: &'a [String],
    /// A lock points at a verified candidate, independently of today's refs.
    pub locked: Option<usize>,
}

/// A candidate whose selected manifest agrees with the package identity and tag.
pub struct Candidate {
    pub version: Version,
    pub source: String,
    pub description: String,
    pub features: BTreeSet<String>,
    /// Optional identity for content equivalence within an equal-precedence tie.
    /// A caller can supply a digest of the verified package tree.
    pub content: Option<String>,
    pub patched: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum SelectionError {
    UnsatisfiedDemand(usize),
    IncompatibleDemands,
    AmbiguousRelease(usize, usize),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Line(u64, u64, u64);

impl Line {
    fn of(version: &Version) -> Self {
        match (version.major, version.minor) {
            (0, 0) => Self(0, 0, version.patch),
            (0, minor) => Self(0, minor, 0),
            (major, _) => Self(major, 0, 0),
        }
    }
}

/// Solve release demands within one package/source family. Keep all satisfying
/// locked edges. Fresh choices minimize the number of compatibility lines
/// before preferring newer releases. Different lines may coexist.
pub fn solve_releases(
    demands: &[Demand<'_>],
    candidates: &[Candidate],
) -> Result<Vec<usize>, SelectionError> {
    solve_releases_excluding(demands, candidates, |_, _| false)
}

/// Solve the same problem after the workspace solver rules out choices whose
/// transitive requirements conflict with the rest of the graph.
pub fn solve_releases_excluding(
    demands: &[Demand<'_>],
    candidates: &[Candidate],
    excludes: impl Fn(usize, usize) -> bool,
) -> Result<Vec<usize>, SelectionError> {
    let lines: Vec<_> = candidates.iter().map(|c| Line::of(&c.version)).collect();
    let mut eligible = Vec::new();
    let mut locked_lines = BTreeMap::new();
    let mut locked = Vec::new();
    for (index, demand) in demands.iter().enumerate() {
        let mut choices: Vec<_> = candidates
            .iter()
            .enumerate()
            .filter_map(|(id, candidate)| {
                (!excludes(index, id)
                    && demand.version.matches(&candidate.version)
                    && demand
                        .features
                        .iter()
                        .all(|f| candidate.features.contains(f)))
                .then_some(id)
            })
            .collect();
        if choices.is_empty() {
            return Err(SelectionError::UnsatisfiedDemand(index));
        }
        if let Some(id) = demand.locked.filter(|id| choices.contains(id))
            && locked_lines
                .get(&lines[id])
                .is_none_or(|&prior| prior == id)
        {
            locked_lines.insert(lines[id], id);
            locked.push(id);
        }
        choices.sort_by(|&a, &b| {
            let (left, right) = (&candidates[a], &candidates[b]);
            (Some(b) == demand.locked)
                .cmp(&(Some(a) == demand.locked))
                .then_with(|| right.version.cmp_precedence(&left.version))
                .then_with(|| right.patched.cmp(&left.patched))
                .then_with(|| left.description.cmp(&right.description))
                .then_with(|| left.source.cmp(&right.source))
        });
        eligible.push(choices);
    }
    if locked.len() == demands.len() {
        return Ok(locked);
    }
    let mut order: Vec<_> = (0..demands.len()).collect();
    order.sort_by_key(|&index| eligible[index].len());
    for limit in 1..=demands
        .len()
        .min(lines.iter().collect::<BTreeSet<_>>().len())
    {
        let mut answer = vec![0; demands.len()];
        if assign(
            &eligible,
            &order,
            &lines,
            limit,
            &mut BTreeMap::new(),
            &mut answer,
        ) {
            check_ties(demands, candidates, &eligible, &lines, &answer)?;
            return Ok(answer);
        }
    }
    Err(SelectionError::IncompatibleDemands)
}

fn assign(
    eligible: &[Vec<usize>],
    order: &[usize],
    lines: &[Line],
    limit: usize,
    selected: &mut BTreeMap<Line, usize>,
    answer: &mut [usize],
) -> bool {
    let Some((&demand, rest)) = order.split_first() else {
        return true;
    };
    for &id in &eligible[demand] {
        let line = lines[id];
        let prior = selected.get(&line).copied();
        if prior.is_some_and(|prior| prior != id) || (prior.is_none() && selected.len() == limit) {
            continue;
        }
        selected.insert(line, id);
        answer[demand] = id;
        if assign(eligible, rest, lines, limit, selected, answer) {
            return true;
        }
        if prior.is_none() {
            selected.remove(&line);
        }
    }
    false
}

fn check_ties(
    demands: &[Demand<'_>],
    candidates: &[Candidate],
    eligible: &[Vec<usize>],
    lines: &[Line],
    answer: &[usize],
) -> Result<(), SelectionError> {
    for (index, &id) in answer.iter().enumerate() {
        if answer
            .iter()
            .enumerate()
            .any(|(edge, &chosen)| chosen == id && demands[edge].locked == Some(id))
        {
            continue;
        }
        let chosen = &candidates[id];
        for &alternative in &eligible[index] {
            let other = &candidates[alternative];
            let patch_preference =
                other.version == chosen.version && other.patched != chosen.patched;
            if other.version.cmp_precedence(&chosen.version).is_eq()
                && !patch_preference
                && other.source != chosen.source
                && !chosen
                    .content
                    .as_ref()
                    .is_some_and(|digest| other.content.as_ref() == Some(digest))
                && answer.iter().enumerate().all(|(edge, &assigned)| {
                    lines[assigned] != lines[id] || eligible[edge].contains(&alternative)
                })
            {
                return Err(SelectionError::AmbiguousRelease(id, alternative));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn candidate(version: &str, hash: char, features: &[&str]) -> Candidate {
        Candidate {
            version: version.parse().unwrap(),
            source: hash.to_string(),
            description: format!("v{version}"),
            content: None,
            patched: false,
            features: features.iter().map(|s| (*s).into()).collect(),
        }
    }

    #[test]
    fn broad_requirement_shares_a_compatible_release_and_can_use_another_line() {
        let releases = [
            candidate("1.0.0", 'a', &[]),
            candidate("1.1.0", 'b', &["f"]),
            candidate("2.0.0", 'c', &[]),
        ];
        let broad = VersionReq::STAR;
        let one = VersionReq::parse("^1").unwrap();
        let old = VersionReq::parse("=1.0.0").unwrap();
        let features = ["f".to_owned()];
        let broad = Demand {
            version: &broad,
            features: &[],
            locked: None,
        };
        let narrowed = Demand {
            version: &one,
            features: &features,
            locked: None,
        };
        let old = Demand {
            version: &old,
            features: &[],
            locked: None,
        };
        assert_eq!(
            solve_releases(&[broad, narrowed], &releases),
            Ok(vec![1, 1])
        );
        let new = VersionReq::parse("^2").unwrap();
        let new = Demand {
            version: &new,
            features: &[],
            locked: None,
        };
        assert_eq!(solve_releases(&[old, new], &releases), Ok(vec![0, 2]));
        assert_eq!(
            solve_releases(
                &[
                    Demand {
                        version: &one,
                        features: &features,
                        locked: None
                    },
                    Demand {
                        version: &VersionReq::STAR,
                        features: &[],
                        locked: None
                    },
                    Demand {
                        version: &VersionReq::parse("=1.0.0").unwrap(),
                        features: &[],
                        locked: None
                    },
                ],
                &releases
            ),
            Err(SelectionError::IncompatibleDemands),
        );
    }

    #[test]
    fn satisfying_lock_wins_and_feature_changes_can_invalidate_it() {
        let releases = [
            candidate("1.0.0", 'a', &[]),
            candidate("1.1.0", 'b', &["f"]),
        ];
        let one = VersionReq::parse("^1").unwrap();
        let features = ["f".to_owned()];
        assert_eq!(
            solve_releases(
                &[Demand {
                    version: &one,
                    features: &[],
                    locked: Some(0)
                }],
                &releases
            ),
            Ok(vec![0])
        );
        assert_eq!(
            solve_releases(
                &[Demand {
                    version: &one,
                    features: &features,
                    locked: Some(0)
                }],
                &releases
            ),
            Ok(vec![1])
        );
    }

    #[test]
    fn equal_precedence_needs_a_lock_patch_or_equal_content() {
        let mut releases = [
            candidate("1.0.0", 'a', &[]),
            candidate("1.0.0+build", 'b', &[]),
        ];
        let star = VersionReq::STAR;
        let fresh = || Demand {
            version: &star,
            features: &[],
            locked: None,
        };
        assert_eq!(
            solve_releases(&[fresh()], &releases),
            Err(SelectionError::AmbiguousRelease(0, 1))
        );
        assert_eq!(
            solve_releases(
                &[
                    Demand {
                        locked: Some(1),
                        ..fresh()
                    },
                    fresh()
                ],
                &releases
            ),
            Ok(vec![1, 1])
        );
        releases[1].patched = true;
        assert_eq!(
            solve_releases(&[fresh()], &releases),
            Err(SelectionError::AmbiguousRelease(1, 0))
        );
        releases[1].version = releases[0].version.clone();
        assert_eq!(solve_releases(&[fresh()], &releases), Ok(vec![1]));
        releases[1].patched = false;
        releases[0].content = Some("same verified tree".into());
        releases[1].content = releases[0].content.clone();
        assert_eq!(solve_releases(&[fresh()], &releases), Ok(vec![0]));
    }
}
