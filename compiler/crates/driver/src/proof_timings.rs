//! Optional worker timings. Ordinary checking passes FactSearch directly.
//! Keep the observations outside the proof, program and incremental keys.
use crate::pipeline::{Chapter13Source, Metadata};
use proverb_core::chapter13::{
    LogicalTy, Tm,
    check::{Common, CommonJoin, Search, SearchContext, Why},
    kernel::{Inst, Kernel, PublicTm},
    lookup::declared,
};
use proverb_elab::from_typed::FactSearch;
use proverb_store::terms::Store;
use serde_json::{Value, json};
use std::{collections::HashMap, sync::Mutex, time::Instant};

#[derive(Default)]
pub(super) struct Profile<'a> {
    // The coordinator collects whole rows. A worker writes only to
    // its own row until the function has returned, including on error.
    done: Mutex<Vec<Body>>,
    worker: Option<Worker<'a>>,
}

struct Worker<'a> {
    output: &'a Mutex<Vec<Body>>,
    function: String,
    start: Instant,
    requests: Mutex<Vec<Request>>,
}

struct Body {
    function: String,
    work_ms: f64,
    requests: Vec<Request>,
}

struct Request {
    kind: &'static str,
    holes: Vec<u32>,
    work_ms: f64,
    found: Option<bool>,
}

impl Drop for Worker<'_> {
    fn drop(&mut self) {
        let work_ms = elapsed(self.start);
        let requests = std::mem::take(self.requests.get_mut().unwrap());
        self.output.lock().unwrap().push(Body {
            function: std::mem::take(&mut self.function),
            work_ms,
            requests,
        });
    }
}

fn elapsed(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
}

impl Profile<'_> {
    fn record(&self, kind: &'static str, holes: Vec<u32>, work_ms: f64, found: Option<bool>) {
        if let Some(worker) = &self.worker {
            worker.requests.lock().unwrap().push(Request {
                kind,
                holes,
                work_ms,
                found,
            });
        }
    }

    pub(super) fn report(self, source: &Chapter13Source, loaded: &Metadata) -> Value {
        let mut rows = self.done.into_inner().unwrap();
        rows.sort_unstable_by(|a, b| a.function.cmp(&b.function));
        let mut lines = HashMap::<_, Vec<u32>>::new();
        let mut bodies = Vec::with_capacity(rows.len());
        for row in rows {
            let mut body = json!({"function": row.function, "work_ms": row.work_ms});
            let mut sites = HashMap::new();
            if let Some(f) = declared(&source.origins, &row.function)
                && let Some(file) = loaded.files.get(f.file as usize)
            {
                // Index a file once. Even for one generated line, never
                // scan from its beginning for each individual request.
                let ends = lines.entry(f.file).or_insert_with(|| {
                    file.text
                        .match_indices('\n')
                        .map(|(i, _)| i as u32)
                        .collect()
                });
                let location = |node| {
                    let span = file.span_of(node);
                    let line = ends.partition_point(|&end| end < span.start) + 1;
                    json!({"line": line, "start": span.start, "end": span.end})
                };
                body["file"] = json!(file.path);
                body["declaration"] = location(f.decl.0);
                for (hole, node) in f.origins.proof_nodes() {
                    sites.insert(hole, location(node.0));
                }
            }
            let mut requests = Vec::with_capacity(row.requests.len());
            for request in row.requests {
                let mut event = json!({"kind": request.kind, "work_ms": request.work_ms});
                if let Some(found) = request.found {
                    event["found"] = json!(found);
                }
                // A single search can fill a compound term. Attribute the
                // time once to the group, never once per subexpression.
                event["holes"] = Value::Array(
                    request
                        .holes
                        .iter()
                        .map(|id| json!({"id": id, "source": sites.get(id)}))
                        .collect(),
                );
                requests.push(event);
            }
            body["requests"] = Value::Array(requests);
            bodies.push(body);
        }
        Value::Array(bodies)
    }
}

type Scope = [(String, LogicalTy)];

impl Search for Profile<'_> {
    fn for_body(&self, name: &str) -> Option<Box<dyn Search + '_>> {
        Some(Box::new(Profile {
            worker: Some(Worker {
                output: &self.done,
                function: name.to_owned(),
                requests: Mutex::default(),
                start: Instant::now(),
            }),
            done: Mutex::default(),
        }))
    }

    fn has_public(&self, st: &Store, l: &Scope, name: &str) -> bool {
        FactSearch.has_public(st, l, name)
    }

    fn public_fact(
        &self,
        k: &Kernel<'_>,
        st: &mut Store,
        l: &Scope,
        name: &str,
        inst: &Inst,
        template: Tm,
    ) -> Option<PublicTm> {
        FactSearch.public_fact(k, st, l, name, inst, template)
    }

    fn solve(
        &self,
        context: SearchContext<'_, '_>,
        st: &mut Store,
        l: &Scope,
        a: &LogicalTy,
    ) -> Option<Tm> {
        self.solve_or_why(context, st, l, a).ok()
    }

    fn solve_or_why(
        &self,
        context: SearchContext<'_, '_>,
        st: &mut Store,
        l: &Scope,
        a: &LogicalTy,
    ) -> Result<Tm, Option<Why>> {
        let hole = context.hole;
        let t = Instant::now();
        let result = FactSearch.solve_or_why(context, st, l, a);
        let ms = elapsed(t);
        self.record(
            "solve",
            hole.into_iter().collect(),
            ms,
            Some(result.is_ok()),
        );
        result
    }

    fn complete(
        &self,
        context: SearchContext<'_, '_>,
        st: &mut Store,
        l: &Scope,
        term: &Tm,
        a: &LogicalTy,
    ) -> Result<Vec<(u32, Tm)>, Option<Why>> {
        let t = Instant::now();
        let result = FactSearch.complete(context, st, l, term, a);
        let ms = elapsed(t);
        let holes = term
            .holes(st)
            .into_iter()
            .filter_map(|(id, now)| now.is_none().then_some(id))
            .collect();
        self.record("complete", holes, ms, Some(result.is_ok()));
        result
    }

    fn stated(
        &self,
        context: SearchContext<'_, '_>,
        st: &mut Store,
        l: &Scope,
        value: &Tm,
    ) -> Option<(Tm, Vec<(u32, Tm)>)> {
        let t = Instant::now();
        let result = FactSearch.stated(context, st, l, value);
        let ms = elapsed(t);
        let holes = value
            .holes(st)
            .into_iter()
            .filter_map(|(id, now)| now.is_none().then_some(id))
            .collect();
        self.record("stated", holes, ms, Some(result.is_some()));
        result
    }

    fn common(
        &self,
        context: SearchContext<'_, '_>,
        st: &mut Store,
        join: &CommonJoin<'_>,
    ) -> Common {
        let t = Instant::now();
        let result = FactSearch.common(context, st, join);
        self.record("join", vec![], elapsed(t), None);
        result
    }
}
