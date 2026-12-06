//! Canonical wire comparison of source-representable runtime boundaries. Lean
//! has additional internal sequence nodes; those are excluded by the static
//! source shape, never by whichever points Rust happens to emit.
use super::*;
use proverb_core::typed_postcondition::{
    control::{Origin, Phase, PointState},
    loops::trace,
};
use std::collections::{BTreeMap, BTreeSet};

struct Paths {
    paths: BTreeMap<Vec<usize>, Vec<Value>>,
    source_boundaries: BTreeSet<String>,
    types: BTreeMap<String, Ty>,
}
impl Paths {
    fn new(f: &FnDecl) -> Result<Self, String> {
        let mut result = Self {
            paths: BTreeMap::new(),
            source_boundaries: BTreeSet::new(),
            types: f
                .params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect(),
        };
        fn walk(out: &mut Paths, code: &Stmt, rust: Vec<usize>, lean: Vec<Value>) {
            out.paths.insert(rust.clone(), lean.clone());
            out.source_boundaries
                .insert(serde_json::to_string(&lean).unwrap());
            let mut child = |i: usize, steps: Vec<Value>, body: &Stmt| {
                let rp = rust.iter().copied().chain([i]).collect();
                let lp = lean.iter().cloned().chain(steps).collect();
                walk(out, body, rp, lp);
            };
            match code {
                Stmt::Block(xs) => {
                    for (i, x) in xs.iter().enumerate() {
                        let steps = std::iter::repeat_n(json!("right"), i)
                            .chain((i + 1 < xs.len()).then(|| json!("left")))
                            .collect();
                        child(i, steps, x);
                    }
                }
                Stmt::Ite(_, a, b) => {
                    child(0, vec![json!({"arm":"true"})], a);
                    child(1, vec![json!({"arm":"false"})], b);
                }
                Stmt::CaseE(_, arms) | Stmt::CasePlace(_, _, arms) => {
                    for (i, a) in arms.iter().enumerate() {
                        child(i, vec![json!({"arm":a.variant})], &a.body);
                    }
                }
                Stmt::Loop(_, body) => child(0, vec![json!("loop")], body),
                Stmt::Var(name, ty) => {
                    out.types.insert(name.clone(), ty.clone());
                }
                _ => {}
            }
        }
        walk(
            &mut result,
            f.body.as_ref().ok_or("trace comparison: missing body")?,
            vec![],
            vec![],
        );
        Ok(result)
    }
    fn path(&self, path: &[usize]) -> Result<Value, String> {
        self.paths
            .get(path)
            .map(|p| json!(p))
            .ok_or("trace comparison: unknown source path".into())
    }
    fn state(&self, s: &PointState, f: &FnDecl) -> Value {
        json!({"locals":s.locals.iter().map(|(name,local)|json!({"name":name,"type":local.ty,"value":local.value,"readable":local.readable})).collect::<Vec<_>>(),"result_type":f.ret,"models":s.models.iter().map(|(name,value)|json!([name,value])).collect::<Vec<_>>(),"evidence":s.evidence.iter().map(|(application,proof)|json!([application,proof])).collect::<Vec<_>>(),"entry_inputs":s.entry_inputs.iter().map(|(name,value)|json!([name,value])).collect::<Vec<_>>()})
    }
    fn telescope(
        &self,
        s: &PointState,
        f: &FnDecl,
        parameters: &[TypeParameter],
        snapshot_parameters: &[String],
        entry_count: usize,
    ) -> Result<Vec<Value>, String> {
        let has_entry_ranges = f.typed_postcondition.as_ref().is_some_and(|post| {
            !post.entry_range_parameters.is_empty()
                || !post.entry_range_fields.is_empty()
                || !post.entry_range_variants.is_empty()
        });
        let snapshot_count = f.typed_postcondition.as_ref().map_or(0, |post| {
            post.call_result_snapshot_types.len()
                + post
                    .entry_snapshot_groups
                    .iter()
                    .map(|group| 1 + group.len())
                    .sum::<usize>()
                - post.known_snapshot_groups.len()
        });
        let parameter_end = entry_count - usize::from(has_entry_ranges) - snapshot_count;
        let types_end = parameters.len() + snapshot_parameters.len();
        s.binders.iter().map(|b|{
            let path=||self.path(&b.path);
            let origin=match &b.origin {
                Origin::Entry(i) if *i<parameters.len()=>json!({"kind":"model","name":parameters[*i].name}),
                Origin::Entry(i) if *i<types_end=>json!({"kind":"snapshot_type","name":snapshot_parameters[*i-parameters.len()]}),
                Origin::Entry(i) if *i<parameter_end-f.params.len()=>json!({"kind":"evidence","application":s.evidence[*i-types_end].0}),
                Origin::Entry(i) if *i == parameter_end && has_entry_ranges=>json!({"kind":"entryRanges"}),
                Origin::Entry(i) if *i >= parameter_end=>json!({"kind":"entrySnapshot"}),
                Origin::Entry(i)=>{let p=&f.params[*i-(parameter_end-f.params.len())];json!({"kind":"parameter","name":p.name,"type":p.ty})},
                Origin::CallFinal(name)=>json!({"kind":"callFinal","path":path()?,"name":name,"type":self.types.get(name).ok_or("trace comparison: missing call result type")?}),
                Origin::CallResult(name)=>json!({"kind":"callResult","path":path()?,"name":name,"type":self.types.get(name).ok_or("trace comparison: missing call result type")?}),
                Origin::CallFinalSnapshot(name)=>json!({"kind":"callFinalSnapshot","path":path()?,"name":name}),
                Origin::CallSnapshot(name)=>json!({"kind":"callSnapshot","path":path()?,"name":name}),
                Origin::CallFieldSnapshot(name,_,fields)=>json!({"kind":"callFieldSnapshot","path":path()?,"name":name,"fields":fields}),
                Origin::CallVariantSnapshot(name,_,variant,fields)=>json!({"kind":"callVariantSnapshot","path":path()?,"name":name,"variant":variant,"fields":fields}),
                Origin::EntryRequirement=>json!({"kind":"entryRequirement"}),
                Origin::CallGuarantee=>json!({"kind":"callGuarantee","path":path()?}),
                Origin::ComparisonResult(name)=>json!({"kind":"comparisonResult","path":path()?,"name":name}),
                Origin::ComparisonFacts=>json!({"kind":"comparisonFacts","path":path()?}),
                Origin::BranchGuard(value)=>json!({"kind":"guard","path":path()?,"value":value}),
                Origin::EnumPayload {variant,name,ty}=>json!({"kind":"enumPayload","path":path()?,"variant":variant,"name":name,"type":ty}),
                Origin::EnumGuard(variant)=>json!({"kind":"enumGuard","path":path()?,"variant":variant}),
                Origin::LoopInvariant(label)=>json!({"kind":"invariant","path":path()?,"label":label}),
                Origin::LoopValue(name)=>json!({"kind":"headValue","path":path()?,"name":name,"type":self.types.get(name).ok_or("trace comparison: missing head value type")?}),
                Origin::LoopPremise(label)=>json!({"kind":"headPremise","path":path()?,"label":label}),
                _=>return Err("trace comparison: unexpected source join binder".into()),
            };
            Ok(json!({"origin":origin,"domain":b.domain}))
        }).collect()
    }
}
fn canonical(mut wire: Value, paths: &Paths) -> Result<Value, String> {
    for kind in ["points", "loops", "jumps"] {
        let entries = wire[kind]
            .as_array_mut()
            .ok_or("trace comparison: missing report list")?;
        if kind == "points" {
            entries.retain(|v| {
                paths
                    .source_boundaries
                    .contains(&serde_json::to_string(&v["path"]).unwrap())
            });
        }
        for entry in entries.iter_mut() {
            let models = entry["state"]["models"]
                .as_array_mut()
                .ok_or("trace comparison: missing model captures")?;
            models.sort_by_key(|m| m[0].as_str().unwrap().to_string());
        }
        entries.sort_by_key(|v| serde_json::to_string(v).unwrap());
        if kind == "points" {
            entries.dedup();
        }
    }
    Ok(wire)
}
pub(super) fn rust(
    program: &Program,
    f: &FnDecl,
    parameters: &[TypeParameter],
    bounds: &[proverb_core::TraitApplication],
) -> Result<Value, String> {
    let plan = trace::derive(
        program,
        f,
        f.typed_postcondition.as_ref().unwrap(),
        parameters,
        bounds,
        None,
    )?;
    let paths = Paths::new(f)?;
    let telescope = |s| {
        paths.telescope(
            s,
            f,
            parameters,
            &plan.snapshot_parameters,
            plan.entry_domains.len(),
        )
    };
    let points=plan.report.points.iter().map(|p|Ok(json!({"path":paths.path(&p.boundary.path)?,"phase":match p.boundary.phase{Phase::Before=>"before",Phase::After=>"after"},"state":paths.state(&p.state,f),"telescope":telescope(&p.state)?,"goal":p.goal}))).collect::<Result<Vec<_>,String>>()?;
    let loops=plan.report.loops.iter().map(|p|Ok(json!({"path":paths.path(&p.path)?,"label":p.label,"state":paths.state(&p.state,f),"telescope":telescope(&p.state)?,"carried":p.carried,"invariant_type":p.invariant_type,"entry_goal":p.entry_goal,"head_goal":p.head_goal}))).collect::<Result<Vec<_>,String>>()?;
    let jumps=plan.report.jumps.iter().map(|p|Ok(json!({"path":paths.path(&p.path)?,"target_path":paths.path(&p.target_path)?,"label":p.label,"kind":match p.kind{trace::JumpKind::Continue=>"continue",trace::JumpKind::Break=>"break"},"actual_values":p.values,"state":paths.state(&p.state,f),"telescope":telescope(&p.state)?,"goal":p.goal}))).collect::<Result<Vec<_>,String>>()?;
    canonical(json!({"points":points,"loops":loops,"jumps":jumps}), &paths)
}
pub(super) fn lean(request: &Value, response: &mut Value) -> Result<(), String> {
    if response["ok"] == true && request["include_trace"] == true {
        let f: FnDecl =
            serde_json::from_value(request["function"].clone()).map_err(|e| e.to_string())?;
        response["trace"] = canonical(response["trace"].take(), &Paths::new(&f)?)?;
    }
    Ok(())
}
