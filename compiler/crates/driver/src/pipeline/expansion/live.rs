//! Expand again what an edit reaches. Whether it reaches a function is told
//! by what the type check of its last expansion read, and of the items that
//! were generated for it. Such a function goes back to its source. The rest
//! of the package stays expanded, so that each round resolves and checks
//! little more than these functions.
use super::*;
use proverb_resolve::BodyRevision;
use proverb_types::replay::SourceCache;

/// What is kept of the stages that expansion reads. Each round is one more
/// revision for them.
pub(in crate::pipeline) struct Live<'a> {
    pub(in crate::pipeline) resolution: &'a mut ResolutionSession,
    pub(in crate::pipeline) bodies: &'a mut ResidentBodies,
    pub(in crate::pipeline) cache: Option<&'a dyn SourceCache>,
    pub(in crate::pipeline) target: proverb_target::Target,
    pub(in crate::pipeline) threads: usize,
}

impl Live<'_> {
    pub(super) fn reborrow(&mut self) -> Live<'_> {
        Live {
            resolution: self.resolution,
            bodies: self.bodies,
            ..*self
        }
    }
}

/// The files that the rounds of a whole package are about, beside those
/// with a callback left.
#[derive(Default)]
struct Whole {
    /// Those whose sources write what looks like a generated name.
    crowded: Vec<usize>,
    /// Those that the last round rewrote, and the revision that it read.
    /// None before the first one, which is about every file.
    last: Option<(Vec<usize>, BodyRevision)>,
}

impl Whole {
    /// The functions that the last round wrote.
    fn written(&self, resolved: &Resolved) -> Option<HashSet<(FileId, u32)>> {
        let (_, last) = self.last.as_ref()?;
        let revision = resolved.body_revision()?;
        if let Some(bodies) = revision.changes_since(last) {
            return Some(bodies.iter().copied().collect());
        }
        let edit = revision.declarations_since(last)?;
        let written = edit.added.iter().chain(&edit.changed).chain(&edit.bodies);
        Some(written.copied().collect())
    }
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
    /// For an expansion that follows no earlier one.
    whole: Option<Whole>,
    reused: bool,
    spent: Duration,
}

impl<'a> Rounds<'a> {
    fn new(prefix: &'a proverb_sysroot::Prefix, live: Live<'a>, whole: Option<Whole>) -> Self {
        Self {
            prefix,
            live,
            whole,
            reused: true,
            spent: Duration::ZERO,
        }
    }

    fn resolve(&mut self, inputs: &Inputs) -> Arc<Resolved> {
        let start = Instant::now();
        let (std, threads) = (&self.prefix.resolved, self.live.threads);
        let (resolved, reused) = (self.live.resolution).resolve(std, inputs.clone(), threads);
        self.spent += start.elapsed();
        self.reused &= reused;
        if resolved.errors() == 0 {
            (self.live.bodies).advance(&resolved, threads, callbacks::is_generated);
        }
        resolved
    }
}

impl Outcome {
    /// Whether nothing is left to expand and nothing is wrong.
    pub(super) fn is_complete(&self, expansion: &Expansion) -> bool {
        self.resolved.errors() == 0
            && self.reports.is_empty()
            && !requires_expansion(&expansion.to.files)
    }
}

const KNOWN: &str = "the signatures of this revision";

impl Expansion {
    /// Follow edits to the inputs, and say whether any function was expanded
    /// again. None if that takes an expansion of the whole package.
    pub(super) fn advance(
        &mut self,
        options: &Options,
        prefix: &proverb_sysroot::Prefix,
        live: Live<'_>,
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
        let mut rounds = Rounds::new(prefix, live, None);
        let Some((mut next, resolved)) = self.reopen(step, &mut rounds, inputs, wrappers) else {
            return Ok(None);
        };
        let open = requires_expansion(&next.to.files);
        let outcome = next.finish(rounds, resolved);
        // An edit that leaves something to do is not followed: the next one
        // goes on from the last expansion that was complete.
        if outcome.is_complete(&next) {
            *self = next;
            self.verify(options, prefix, inputs, wrappers)?;
            wrappers.clone_from(&self.to_wrappers);
        } else {
            *wrappers = next.to_wrappers;
        }
        Ok(Some((Expanded::Resolved(outcome), open)))
    }

    /// Expand a whole package beside the shipped library, and say what the
    /// expansion came to.
    pub(super) fn whole(
        options: &Options,
        prefix: &proverb_sysroot::Prefix,
        live: Live<'_>,
        inputs: Inputs,
        wrappers: &Arc<Vec<FileWrappers>>,
    ) -> Result<(Self, Outcome)> {
        let files = inputs.files.iter().enumerate();
        let crowded = files.filter(|(_, file)| callbacks::crowds(file.text.as_str()));
        let whole = Whole {
            crowded: crowded.map(|(slot, _)| slot).collect(),
            last: None,
        };
        let mut rounds = Rounds::new(prefix, live, Some(whole));
        let mut next = Self {
            from: inputs.clone(),
            from_wrappers: wrappers.clone(),
            to: inputs,
            to_wrappers: wrappers.clone(),
            trace: Trace::default(),
        };
        let resolved = next.resolve(&mut rounds);
        let outcome = next.finish(rounds, resolved);
        if outcome.is_complete(&next) {
            for file in &*next.from.files {
                next.trace.alias(file);
            }
            next.verify(options, prefix, &next.from, &next.from_wrappers)?;
        }
        Ok((next, outcome))
    }

    /// Expand in rounds what is left to expand.
    fn finish(&mut self, mut rounds: Rounds<'_>, mut resolved: Arc<Resolved>) -> Outcome {
        let mut reports = Vec::new();
        while resolved.errors() == 0 && requires_expansion(&self.to.files) {
            match self.round(&mut rounds, &resolved) {
                Ok(true) => {}
                // What is wrong is told of the program alone.
                _ if self.clear() => {}
                Ok(false) => break,
                Err(found) => {
                    reports = found;
                    break;
                }
            }
            // The session takes this revision on in place.
            drop(resolved);
            resolved = self.resolve(&mut rounds);
        }
        Outcome {
            resolved,
            reports,
            reused: rounds.reused,
            spent: rounds.spent,
        }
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
            if self.trace.joins(item, |name| source.text(name)) {
                return None;
            }
            owners.push(item.span().start);
        }
        Some(owners)
    }

    /// The files that a round is about, by their slots.
    fn open(&self, whole: Option<&Whole>) -> Vec<usize> {
        let files = self.to.files.iter().enumerate();
        let open = files.filter(|(_, file)| file.parsed.tree.has_callbacks());
        let mut open: Vec<_> = open.map(|(slot, _)| slot).collect();
        let Some(whole) = whole else {
            return open;
        };
        // A function with a closure-typed parameter changes together with
        // its callers, which can be anywhere.
        let typed = |slot: &usize| {
            let mut callbacks = self.to.files[*slot].parsed.tree.root().callbacks();
            callbacks.any(|n| n.kind() == Kind::ClosureType)
        };
        match &whole.last {
            Some((written, _)) if !open.iter().any(typed) => {
                open.extend(written.iter().chain(&whole.crowded));
                open.sort_unstable();
                open.dedup();
                open
            }
            _ => (0..self.to.files.len()).collect(),
        }
    }

    /// One round for the functions that are not expanded yet.
    fn round(
        &mut self,
        rounds: &mut Rounds<'_>,
        resolved: &Resolved,
    ) -> std::result::Result<bool, Vec<(FileId, Diagnostic)>> {
        let live = &mut rounds.live;
        let (std, threads) = (&rounds.prefix.types, live.threads);
        if live.bodies.signatures(resolved).is_none() {
            let begun = (live.bodies).begin(std, resolved, threads, live.target, live.cache);
            begun.expect("a revision without errors");
        }
        let first = resolved.world.files.len() - self.to.files.len();
        let open = self.open(rounds.whole.as_ref()).into_iter();
        let files: Vec<_> = open.map(|slot| FileId((first + slot) as u32)).collect();
        let whole = rounds.whole.as_ref();
        let written = whole.and_then(|whole| whole.written(resolved));
        let left = self.trace.left.clone();
        let left = left.iter().enumerate();
        let left = left.filter_map(|(slot, left)| {
            Some((FileId((first + slot) as u32), left.as_ref()?.items()))
        });
        let scope = callbacks::Scope {
            files: &files,
            functions: &live.bodies.functions(resolved, &files).expect(KNOWN),
            left: &left.collect::<Vec<_>>(),
            written: written.as_ref(),
            threads,
        };
        let sigs = live.bodies.signatures(resolved).expect(KNOWN);
        let readers = callbacks::readers(resolved, scope, sigs);
        let checked = (live.bodies)
            .select(resolved, threads, &readers)
            .expect(KNOWN);
        let before = self.to.files.clone();
        let files = Arc::make_mut(&mut self.to.files).as_mut_slice();
        let wrappers = Arc::make_mut(&mut self.to_wrappers).as_mut_slice();
        let trace = &mut self.trace;
        let changed = super::round(resolved, &checked, scope, files, wrappers, trace)?;
        if let Some(whole) = &mut rounds.whole {
            let slots = before.iter().zip(&*self.to.files).enumerate();
            let written = slots.filter(|(_, (old, new))| !Arc::ptr_eq(old, new));
            let written = written.map(|(slot, _)| slot).collect();
            whole.last = resolved.body_revision().map(|r| (written, r.clone()));
        }
        Ok(changed)
    }
}
