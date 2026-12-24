//! Expand again what an edit reaches. Whether it reaches a function is told
//! by what the type check of its last expansion read, and of the items that
//! were generated for it. Such a function goes back to its source. The rest
//! of the package stays expanded, so that each round resolves and checks
//! little more than these functions.
use super::*;

/// What a session keeps of the stages that expansion reads. Each round is
/// one more revision for them.
pub(in crate::pipeline) struct Live<'a> {
    pub(in crate::pipeline) resolution: &'a mut ResolutionSession,
    pub(in crate::pipeline) bodies: &'a mut ResidentBodies,
    pub(in crate::pipeline) threads: usize,
}

/// The last revision of an expansion.
pub(in crate::pipeline) struct Outcome {
    pub(in crate::pipeline) resolved: Arc<Resolved>,
    /// What is wrong with a callback.
    pub(in crate::pipeline) reports: Vec<(FileId, Diagnostic)>,
    /// Whether every revision was resolved from the one before.
    pub(in crate::pipeline) reused: bool,
    /// The time that resolving took.
    pub(in crate::pipeline) spent: Duration,
}

/// The revisions of one request.
struct Rounds<'a> {
    prefix: &'a proverb_sysroot::Prefix,
    live: Live<'a>,
    reused: bool,
    spent: Duration,
}

impl Rounds<'_> {
    fn resolve(&mut self, inputs: &Inputs) -> Arc<Resolved> {
        let start = Instant::now();
        let (std, threads) = (&self.prefix.resolved, self.live.threads);
        let (resolved, reused) = (self.live.resolution).resolve(std, inputs.clone(), threads);
        self.spent += start.elapsed();
        self.reused &= reused;
        if resolved.errors() == 0 {
            (self.live.bodies).advance(&resolved, callbacks::is_generated);
        }
        resolved
    }
}

impl Expansion {
    /// Follow edits to the inputs, and say whether any function was expanded
    /// again. None if that takes an expansion of the whole package.
    pub(super) fn advance(
        &mut self,
        options: &Options,
        prefix: &proverb_sysroot::Prefix,
        live: Option<Live<'_>>,
        inputs: &Inputs,
        wrappers: &mut Arc<Vec<FileWrappers>>,
    ) -> Result<Option<(Expanded, bool)>> {
        let Some(step) = self.follow(inputs, wrappers, &Open::new()) else {
            return Ok(None);
        };
        if step.declared.is_empty() {
            self.take(step, inputs, wrappers);
            self.verify(options, prefix, inputs, wrappers)?;
            wrappers.clone_from(&self.to_wrappers);
            return Ok(Some((Expanded::Ready(self.to.clone()), false)));
        }
        let Some(live) = live else {
            return Ok(None);
        };
        let mut rounds = Rounds {
            prefix,
            live,
            reused: true,
            spent: Duration::ZERO,
        };
        let Some((mut next, mut resolved)) = self.reopen(step, &mut rounds, inputs, wrappers)
        else {
            return Ok(None);
        };
        let open = requires_expansion(&next.to.files);
        let mut reports = Vec::new();
        while resolved.errors() == 0 && requires_expansion(&next.to.files) {
            match next.round(&rounds.live, &resolved) {
                None => return Ok(None),
                Some(Ok(true)) => {}
                // What is wrong is told of the program alone.
                Some(_) if next.clear() => {}
                Some(Ok(false)) => break,
                Some(Err(found)) => {
                    reports = found;
                    break;
                }
            }
            // The session takes this revision on in place.
            drop(resolved);
            resolved = next.resolve(&mut rounds);
        }
        // An edit that leaves something to do is not followed: the next one
        // goes on from the last expansion that was complete.
        if resolved.errors() == 0 && !requires_expansion(&next.to.files) {
            *self = next;
            self.verify(options, prefix, inputs, wrappers)?;
            wrappers.clone_from(&self.to_wrappers);
        } else {
            *wrappers = next.to_wrappers;
        }
        let outcome = Outcome {
            resolved,
            reports,
            reused: rounds.reused,
            spent: rounds.spent,
        };
        Ok(Some((Expanded::Resolved(outcome), open)))
    }

    /// Drop what is left of earlier expansions, and say whether anything was.
    fn clear(&mut self) -> bool {
        let count = self.to.files.len();
        let files = Arc::make_mut(&mut self.to.files).as_mut_slice();
        let mut any = false;
        for (file, mut trace) in files.iter_mut().zip(self.trace.files(count)) {
            if trace.left.is_some() {
                let file = Arc::make_mut(file);
                any |= trace.drop_left(&mut file.parsed, &mut file.text, true);
            }
        }
        any
    }

    /// Resolve this revision. What is left of earlier expansions can name
    /// something that is gone, and is dropped if anything is wrong.
    fn resolve(&mut self, rounds: &mut Rounds<'_>) -> Arc<Resolved> {
        let resolved = rounds.resolve(&self.to);
        if resolved.errors() == 0 || !self.clear() {
            return resolved;
        }
        drop(resolved);
        rounds.resolve(&self.to)
    }

    /// Put every function that the edit reaches back to its source.
    fn reopen(
        &self,
        mut step: Step,
        rounds: &mut Rounds<'_>,
        inputs: &Inputs,
        wrappers: &Arc<Vec<FileWrappers>>,
    ) -> Option<(Self, Arc<Resolved>)> {
        let mut open = Open::new();
        loop {
            let mut next = self.clone();
            next.take(step, inputs, wrappers);
            let resolved = next.resolve(rounds);
            let first = resolved.world.files.len() - inputs.files.len();
            let mut places: BTreeMap<usize, Vec<u32>> = BTreeMap::new();
            if resolved.errors() == 0 {
                for (file, node) in rounds.live.bodies.reached(&resolved)? {
                    if let Some(slot) = (file.0 as usize).checked_sub(first) {
                        let at = resolved.world.file(file).parsed.tree.node(node);
                        places.entry(slot).or_default().push(at.span().start);
                    }
                }
            } else {
                // What was generated can name something that is gone.
                for (slot, names) in resolved.files[first..].iter().enumerate() {
                    let errors = names.diags.iter().filter(|d| !d.is_warning());
                    let at: Vec<_> = errors.map(|d| d.primary.span.start).collect();
                    if !at.is_empty() {
                        places.insert(slot, at);
                    }
                }
            }
            let mut more = false;
            for (slot, places) in places {
                for at in next.owners(slot, &places)? {
                    more |= open.entry(slot).or_default().insert(at);
                }
            }
            if !more {
                return Some((next, resolved));
            }
            step = self.follow(inputs, wrappers, &open)?;
        }
    }

    /// Where the declarations start in the source whose expansion holds one
    /// of these places. None if one was expanded together with others.
    fn owners(&self, slot: usize, places: &[u32]) -> Option<Vec<u32>> {
        let Some(moves) = self.trace.places.get(slot).and_then(Option::as_ref) else {
            return Some(Vec::new());
        };
        let source = splice::File::from(&self.from.files[slot]);
        let to = splice::File::from(&self.to.files[slot]);
        let now: HashMap<u32, u32> = moves.iter().copied().collect();
        let items = to.items();
        let expanded: HashMap<u32, Node<'_>> = (items.iter().copied())
            .flat_map(splice::declarations)
            .map(|item| (item.span().start, item))
            .collect();
        let written = (source.items().into_iter())
            .flat_map(splice::declarations)
            .filter(|item| item.kind() != Kind::ImplItem && splice::has_callbacks(*item))
            .filter_map(|item| {
                let to = *expanded.get(now.get(&item.span().start)?)?;
                // Some are back in the source already.
                (!splice::has_callbacks(to)).then_some((item, to))
            });
        let end = moves.last()?.1;
        let generated = &items[items.partition_point(|item| item.span().start < end)..];
        let generated = splice::Generated::new(to, generated);
        let hit: Vec<usize> = (places.iter())
            .filter_map(|&at| generated.position(at))
            .collect();
        let mut owners = Vec::new();
        for (item, now) in written {
            let span = now.span();
            let inside = |at: &u32| (span.start..span.end).contains(at);
            let made = || {
                let used = generated.used(to.text(now));
                hit.iter().any(|&i| used[i])
            };
            if !places.iter().any(inside) && (hit.is_empty() || !made()) {
                continue;
            }
            let shares = |n: Node<'_>| {
                n.kind() == Kind::ClosureType
                    || n.kind() == Kind::Ident && self.trace.shares(source.text(n))
            };
            if item.subtree().any(shares) {
                return None;
            }
            owners.push(item.span().start);
        }
        Some(owners)
    }

    /// One round for the functions that are back in the source. None if the
    /// session does not know the signatures of this revision.
    fn round(
        &mut self,
        live: &Live<'_>,
        resolved: &Resolved,
    ) -> Option<std::result::Result<bool, Vec<(FileId, Diagnostic)>>> {
        let first = resolved.world.files.len() - self.to.files.len();
        let open = (self.to.files.iter().enumerate())
            .filter(|(_, file)| file.parsed.tree.has_callbacks())
            .map(|(slot, _)| FileId((first + slot) as u32));
        let files: Vec<_> = open.collect();
        let left = self.trace.left.clone();
        let left = left.iter().enumerate();
        let left = left.filter_map(|(slot, left)| {
            Some((FileId((first + slot) as u32), left.as_ref()?.items()))
        });
        let scope = callbacks::Scope {
            files: &files,
            functions: &live.bodies.functions(resolved, &files)?,
            left: &left.collect::<Vec<_>>(),
            threads: live.threads,
        };
        let readers = callbacks::readers(resolved, scope, live.bodies.signatures(resolved)?);
        let checked = live.bodies.select(resolved, live.threads, &readers)?;
        let files = Arc::make_mut(&mut self.to.files).as_mut_slice();
        let wrappers = Arc::make_mut(&mut self.to_wrappers).as_mut_slice();
        let trace = &mut self.trace;
        Some(super::round(
            resolved, &checked, scope, files, wrappers, trace,
        ))
    }
}
