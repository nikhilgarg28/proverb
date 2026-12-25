//! Where control goes in asm code (`asm.jump`, `asm.label`): which of its
//! statements can run, the branch point of each label, and the paths from
//! there to the label (`asm.label.facts`).

/// A statement of asm code, as far as control goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Step {
    /// Control goes on to the next statement.
    Line,
    /// Control does not go on from it.
    End,
    /// Control goes to the label at the index `to`, and where the jump is
    /// conditional, on to the next statement.
    Jump { to: usize, always: bool },
    /// Control goes on, and arrives here by the jumps that name the label.
    Label,
}

/// The points between the statements: the point before statement `i` is
/// `2 * i`, and where statement `i` is a label, `2 * i + 1` is the point
/// where its ways in meet. The last point is the end of the code.
fn before(i: usize) -> usize {
    2 * i
}

fn meeting(label: usize) -> usize {
    2 * label + 1
}

/// The paths through the asm code of a block.
pub(crate) struct Flow {
    steps: Vec<Step>,
    /// The points where control can come from, for each point.
    from: Vec<Vec<usize>>,
    /// For each point that is reached, the last other point that every path
    /// from the start to it passes; the start's is itself.
    last: Vec<Option<usize>>,
    /// The place of each point that is reached in an order in which `last`
    /// comes before the point.
    order: Vec<usize>,
}

impl Flow {
    pub(crate) fn of(steps: Vec<Step>) -> Flow {
        let points = before(steps.len()) + 1;
        let next = |p: usize| -> [Option<usize>; 2] {
            let i = p / 2;
            match steps.get(i) {
                None => [None, None],
                Some(Step::Label) if p == before(i) => [Some(meeting(i)), None],
                Some(Step::Line | Step::Label) => [Some(before(i + 1)), None],
                Some(Step::End) => [None, None],
                Some(Step::Jump { to, always: true }) => [Some(meeting(*to)), None],
                Some(Step::Jump { to, always: false }) => {
                    [Some(before(i + 1)), Some(meeting(*to))]
                }
            }
        };
        let mut from = vec![vec![]; points];
        // the points in the order in which a walk leaves them for good
        let mut left = vec![];
        let mut seen = vec![false; points];
        seen[0] = true;
        let mut walk = vec![(0, 0)];
        while let Some((p, way)) = walk.last_mut() {
            let p = *p;
            let Some(q) = next(p).get(*way).copied() else {
                left.push(p);
                walk.pop();
                continue;
            };
            *way += 1;
            let Some(q) = q else { continue };
            from[q].push(p);
            if !seen[q] {
                seen[q] = true;
                walk.push((q, 0));
            }
        }
        let mut order = vec![usize::MAX; points];
        for (n, &p) in left.iter().rev().enumerate() {
            order[p] = n;
        }
        // Cooper, Harvey and Kennedy's algorithm for dominators
        let mut last = vec![None; points];
        last[0] = Some(0);
        let mut changed = true;
        while changed {
            changed = false;
            for &p in left.iter().rev().skip(1) {
                let mut common: Option<usize> = None;
                for &q in from[p].iter().filter(|&&q| last[q].is_some()) {
                    common = Some(match common {
                        None => q,
                        Some(c) => meet(&last, &order, c, q),
                    });
                }
                if common != last[p] {
                    last[p] = common;
                    changed = true;
                }
            }
        }
        Flow {
            steps,
            from,
            last,
            order,
        }
    }

    /// Whether control reaches statement `i`, or the end of the code.
    pub(crate) fn reaches(&self, i: usize) -> bool {
        self.last[before(i)].is_some() || self.enters(i)
    }

    pub(crate) fn has_labels(&self) -> bool {
        self.steps.contains(&Step::Label)
    }

    fn enters(&self, i: usize) -> bool {
        self.steps.get(i) == Some(&Step::Label) && self.last[meeting(i)].is_some()
    }

    /// The branch point of the label at `i`, by the statement it is before.
    pub(crate) fn branch(&self, i: usize) -> Option<usize> {
        // no label's meeting point is the last before another's, since the
        // point after that label is on every such path too
        self.last[meeting(i)].map(|p| p / 2)
    }

    /// The statements on the paths from the branch point of the label at
    /// `i` to it that do not come back to the branch point.
    pub(crate) fn paths(&self, i: usize) -> Vec<usize> {
        let Some(branch) = self.last[meeting(i)] else {
            return vec![];
        };
        let mut on = vec![false; self.from.len()];
        let mut work = vec![meeting(i)];
        on[meeting(i)] = true;
        let mut out = vec![];
        while let Some(p) = work.pop() {
            for &q in &self.from[p] {
                if self.steps[q / 2] != Step::Label {
                    out.push(q / 2);
                }
                if q != branch && !on[q] {
                    on[q] = true;
                    work.push(q);
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Whether every path from the start to statement `use_` has run
    /// statement `declares` before it, with nothing of the other paths
    /// between: whether what that one declares is in scope in this one.
    pub(crate) fn sees(&self, declares: usize, use_: usize) -> bool {
        // where it is not reached, that is the error
        if !self.reaches(use_) {
            return true;
        }
        let from = before(declares + 1);
        let mut p = match self.enters(use_) {
            true => meeting(use_),
            false => before(use_),
        };
        while self.order[p] > self.order[from] {
            p = self.last[p].expect("a point that is reached");
        }
        p == from
    }
}

fn meet(last: &[Option<usize>], order: &[usize], mut a: usize, mut b: usize) -> usize {
    while a != b {
        while order[a] > order[b] {
            a = last[a].expect("a point that is reached");
        }
        while order[b] > order[a] {
            b = last[b].expect("a point that is reached");
        }
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;
    use Step::{Label, Line};

    fn jump(to: usize) -> Step {
        Step::Jump { to, always: false }
    }

    fn always(to: usize) -> Step {
        Step::Jump { to, always: true }
    }

    #[test]
    fn the_top_of_a_loop_branches_at_the_end_of_the_line_above() {
        let flow = Flow::of(vec![Line, Label, Line, Line, jump(1)]);
        assert_eq!(flow.branch(1), Some(1));
        assert_eq!(flow.paths(1), [2, 3, 4]);
        assert!(flow.reaches(5));
    }

    #[test]
    fn a_label_that_jumps_skip_to_branches_at_the_first_of_them() {
        // the line that writes before the jump is not on the paths
        let flow = Flow::of(vec![Line, jump(4), Line, jump(4), Label, Line]);
        assert_eq!(flow.branch(4), Some(1));
        assert_eq!(flow.paths(4), [1, 2, 3]);
        assert!(flow.sees(0, 5));
        assert!(!flow.sees(2, 5));
        assert!(flow.sees(2, 3));
    }

    #[test]
    fn a_loop_after_a_jump_past_it_has_a_branch_point_of_its_own() {
        // je 'end; 'next: line; jne 'next; 'end:
        let flow = Flow::of(vec![jump(4), Label, Line, jump(1), Label]);
        assert_eq!(flow.branch(1), Some(1));
        assert_eq!(flow.paths(1), [2, 3]);
        assert_eq!(flow.branch(4), Some(0));
        assert_eq!(flow.paths(4), [0, 2, 3]);
    }

    #[test]
    fn labels_that_jump_to_each_other_have_one_branch_point() {
        // jmp 'b; 'a: line; 'b: jne 'a
        let flow = Flow::of(vec![always(3), Label, Line, Label, jump(1)]);
        assert_eq!(flow.branch(3), Some(0));
        assert_eq!(flow.branch(1), Some(4));
        assert_eq!(flow.paths(1), [4]);
        assert_eq!(flow.paths(3), [0, 2, 4]);
    }

    #[test]
    fn what_only_itself_reaches_is_not_reached() {
        let flow = Flow::of(vec![always(3), Label, always(1), Label]);
        assert!(!flow.reaches(1) && !flow.reaches(2));
        assert!(flow.reaches(3) && flow.reaches(4));
        let flow = Flow::of(vec![Label, always(0)]);
        assert!(!flow.reaches(2));
        let flow = Flow::of(vec![Step::End, Line]);
        assert!(!flow.reaches(1));
    }

    #[test]
    fn two_labels_at_one_place_have_branch_points_of_their_own() {
        let flow = Flow::of(vec![Label, Label, jump(0), jump(1)]);
        assert_eq!(flow.branch(0), Some(0));
        assert_eq!(flow.branch(1), Some(1));
        // the second jump is on a path that goes round before the first jumps
        assert_eq!(flow.paths(0), [2, 3]);
        assert_eq!(flow.paths(1), [2, 3]);
    }

    #[test]
    fn the_last_point_is_the_one_a_search_without_it_finds() {
        // every program of four statements, against the definition: a point
        // is on all paths to another if removing it cuts the other off
        let mut kinds = vec![Line, Label, Step::End];
        kinds.extend((0..4).flat_map(|to| [jump(to), always(to)]));
        let n = kinds.len();
        for code in 0..n.pow(4) {
            let steps: Vec<Step> = (0..4).map(|k| kinds[code / n.pow(k) % n]).collect();
            let sound = |s: &Step| match s {
                Step::Jump { to, .. } => steps[*to] == Label,
                _ => true,
            };
            if !steps.iter().all(sound) {
                continue;
            }
            let flow = Flow::of(steps.clone());
            let cut = |without: Option<usize>| {
                let mut seen = [false; 9];
                let mut work = vec![0];
                while let Some(p) = work.pop() {
                    if seen[p] || Some(p) == without {
                        continue;
                    }
                    seen[p] = true;
                    work.extend((0..9).filter(|&q| flow.from[q].contains(&p)));
                }
                seen
            };
            let all = cut(None);
            for i in (0..4).filter(|&i| steps[i] == Label) {
                let m = meeting(i);
                assert_eq!(flow.last[m].is_some(), all[m], "{steps:?}");
                if !all[m] {
                    continue;
                }
                let on_all: Vec<usize> = (0..9)
                    .filter(|&p| p != m && all[p] && !cut(Some(p))[m])
                    .collect();
                let last = on_all
                    .iter()
                    .copied()
                    .find(|&p| on_all.iter().all(|&q| q == p || !cut(Some(q))[p]));
                assert_eq!(flow.last[m], last, "{steps:?}");
            }
        }
    }
}
