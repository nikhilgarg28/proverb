//! `rust-effects <package> <target folder>` says what each function of a
//! package's bridge can do: which permissions of Proverb it needs.
//!
//! It builds the bridge's Rust side and all crates below it with the bodies of
//! all functions kept, then follows calls from each C function of the bridge.
//! A function that std has no body for has to be in `std.txt`; one that isn't
//! there, or that belongs to C, gives "can't tell".
#![feature(rustc_private)]
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_trait_selection;
extern crate rustc_type_ir;

use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_infer::infer::TyCtxtInferExt;
use rustc_interface::interface::Compiler;
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc, Scalar};
use rustc_middle::mir::{self, CastKind, ConstValue, Rvalue, StatementKind, TerminatorKind};
use rustc_trait_selection::infer::InferCtxtExt;
use rustc_type_ir::Interner;
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, EarlyBinder, Instance, InstanceKind, Ty, TyCtxt, TypeFoldable, TypeVisitableExt};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::process::{Command, exit};

struct Ask;

impl Callbacks for Ask {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        Graph::new(tcx).run();
        Compilation::Stop
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node<'tcx> {
    Fn(Instance<'tcx>),
    /// A method called through `dyn`: any type that was made into one.
    Dyn(DefId, ty::GenericArgs<'tcx>),
    /// What is behind a `dyn` is dropped.
    DropDyn(Option<DefId>),
    /// A call through a function pointer with these parameters and result.
    Pointer(Ty<'tcx>),
    /// Formatting text calls one of the functions that take a `Formatter`,
    /// which writes to one of the types that are a `dyn fmt::Write`.
    Format,
}

struct Graph<'tcx> {
    tcx: TyCtxt<'tcx>,
    table: Vec<(String, Vec<String>)>,
    edges: HashMap<Node<'tcx>, Vec<Node<'tcx>>>,
    /// What a function does by itself.
    own: HashMap<Node<'tcx>, BTreeSet<String>>,
    queue: VecDeque<Node<'tcx>>,
    /// Types made into a `dyn`, with its trait.
    made: HashSet<(Ty<'tcx>, Option<DefId>)>,
    pointers: HashSet<(Instance<'tcx>, Ty<'tcx>)>,
    allocs: HashSet<AllocId>,
}

impl<'tcx> Graph<'tcx> {
    fn new(tcx: TyCtxt<'tcx>) -> Self {
        let table = include_str!("../std.txt").lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()).map(|l| {
            let mut parts = l.split_whitespace();
            (parts.next().unwrap().to_string(), parts.map(String::from).collect())
        }).collect();
        Graph { tcx, table, edges: HashMap::new(), own: HashMap::new(), queue: VecDeque::new(), made: HashSet::new(), pointers: HashSet::new(), allocs: HashSet::new() }
    }

    fn env(&self) -> ty::TypingEnv<'tcx> {
        ty::TypingEnv::fully_monomorphized()
    }

    fn run(mut self) {
        let tcx = self.tcx;
        let starts: Vec<_> = tcx.hir_body_owners().map(|d| d.to_def_id())
            .filter(|d| tcx.def_kind(*d) == DefKind::Fn && !tcx.item_name(*d).as_str().starts_with("check"))
            .filter(|d| !tcx.generics_of(*d).requires_monomorphization(tcx))
            .map(|d| Node::Fn(Instance::mono(tcx, d))).collect();
        self.queue.extend(starts.iter().copied());
        // a type made into a `dyn` later is one that an earlier call may mean
        loop {
            while let Some(node) = self.queue.pop_front() {
                if !self.edges.contains_key(&node) {
                    self.edges.insert(node, vec![]);
                    self.visit(node);
                }
            }
            let before = (self.made.len(), self.pointers.len());
            let open: Vec<_> = self.edges.keys().filter(|n| !matches!(n, Node::Fn(_))).copied().collect();
            for node in open {
                self.edges.insert(node, vec![]);
                self.visit(node);
            }
            if self.queue.iter().all(|n| self.edges.contains_key(n)) && before == (self.made.len(), self.pointers.len()) {
                break;
            }
        }
        let mut lines = BTreeMap::new();
        for s in &starts {
            let Node::Fn(i) = s else { continue };
            lines.insert(tcx.item_name(i.def_id()).to_string(), self.answer(*s));
        }
        for (name, found) in lines {
            let shown: Vec<_> = found.iter().map(|(what, path)| format!("{what} [{}]", path.join(" < "))).collect();
            println!("{name}\t{}", shown.join("\t"));
        }
    }

    /// Everything reached, each with the shortest way there.
    fn answer(&self, start: Node<'tcx>) -> BTreeMap<String, Vec<String>> {
        let mut from: HashMap<Node<'tcx>, Option<Node<'tcx>>> = HashMap::from([(start, None)]);
        let mut queue = VecDeque::from([start]);
        let mut found = BTreeMap::new();
        while let Some(n) = queue.pop_front() {
            for what in self.own.get(&n).into_iter().flatten() {
                found.entry(what.clone()).or_insert_with(|| {
                    let mut path = vec![];
                    let mut at = Some(n);
                    while let Some(x) = at {
                        path.push(self.show(x));
                        at = from[&x];
                    }
                    path
                });
            }
            for next in &self.edges[&n] {
                if !from.contains_key(next) {
                    from.insert(*next, Some(n));
                    queue.push_back(*next);
                }
            }
        }
        found
    }

    fn show(&self, n: Node<'tcx>) -> String {
        match n {
            Node::Fn(i) => self.path(i.def_id()),
            Node::Dyn(d, _) => format!("dyn {}", self.path(d)),
            Node::DropDyn(_) => "drop of a dyn".into(),
            Node::Pointer(t) => format!("fn pointer {t}"),
            Node::Format => "formatting".into(),
        }
    }

    fn path(&self, d: DefId) -> String {
        let path = self.tcx.def_path(d).to_string_no_crate_verbose();
        format!("{}{}", self.tcx.crate_name(d.krate), path)
    }

    fn does(&mut self, node: Node<'tcx>, what: impl Into<String>) {
        self.own.entry(node).or_default().insert(what.into());
    }

    fn edge(&mut self, from: Node<'tcx>, to: Node<'tcx>) {
        self.edges.get_mut(&from).unwrap().push(to);
        self.queue.push_back(to);
    }

    fn visit(&mut self, node: Node<'tcx>) {
        let tcx = self.tcx;
        match node {
            Node::Dyn(method, args) => {
                let of = tcx.parent(method);
                for (t, by) in self.made.clone() {
                    let fits = by.is_some_and(|b| b == of || tcx.supertrait_def_ids(b).any(|s| s == of));
                    if !fits {
                        continue;
                    }
                    let args = tcx.mk_args_from_iter(std::iter::once(t.into()).chain(args.iter().skip(1)));
                    // `dyn FnMut(A)` says nothing of a type made into a `dyn FnMut(B)`
                    let own = args.iter().take(tcx.generics_of(of).count());
                    let (infcx, env) = tcx.infer_ctxt().build_with_typing_env(self.env());
                    if !infcx.type_implements_trait(of, own, env).must_apply_modulo_regions() {
                        continue;
                    }
                    if let Ok(Some(i)) = Instance::try_resolve(tcx, self.env(), method, args) {
                        self.edge(node, Node::Fn(i));
                    }
                }
            }
            Node::DropDyn(of) => {
                for (t, by) in self.made.clone() {
                    if of.is_none() || by.is_none() || by == of || by.is_some_and(|b| tcx.supertrait_def_ids(b).any(|s| Some(s) == of)) {
                        self.dropped(node, t);
                    }
                }
            }
            Node::Pointer(t) => {
                let fit: Vec<_> = self.pointers.iter().filter(|p| p.1 == t).copied().collect();
                if fit.is_empty() {
                    self.does(node, format!("? no function for the pointer {t}"));
                } else if let Some(own) = self.own.get_mut(&node) {
                    own.clear();
                }
                fit.into_iter().for_each(|(i, _)| self.edge(node, Node::Fn(i)));
            }
            Node::Format => {
                for (i, t) in self.pointers.clone() {
                    let parts = t.tuple_fields();
                    if parts.len() == 3 && parts[1].is_ref() && parts[1].builtin_deref(true).unwrap().ty_adt_def().is_some_and(|d| self.path(d.did()) == "core::fmt::Formatter") {
                        self.edge(node, Node::Fn(i));
                    }
                }
                let of = tcx.get_diagnostic_item(rustc_span::Symbol::intern("FmtWrite")).unwrap();
                for m in tcx.associated_item_def_ids(of).iter().filter(|m| ["write_str", "write_char"].contains(&tcx.item_name(**m).as_str())) {
                    self.edge(node, Node::Dyn(*m, tcx.mk_args(&[tcx.types.unit.into()])));
                }
            }
            Node::Fn(i) => self.function(node, i),
        }
    }

    fn dropped(&mut self, node: Node<'tcx>, t: Ty<'tcx>) {
        if !t.needs_drop(self.tcx, self.env()) {
            return;
        }
        if let ty::Dynamic(of, _) = t.kind() {
            self.edge(node, Node::DropDyn(of.principal_def_id()));
        } else {
            self.edge(node, Node::Fn(Instance::resolve_drop_glue(self.tcx, t)));
        }
    }

    fn function(&mut self, node: Node<'tcx>, i: Instance<'tcx>) {
        let tcx = self.tcx;
        let id = i.def_id();
        let path = self.path(id);
        if let InstanceKind::Virtual(method, _) = i.def {
            return self.edge(node, Node::Dyn(method, i.args));
        }
        if tcx.is_constructor(id) {
            return;
        }
        // The longest entry that fits. One with `!` counts even if there is a body
        let has_body = !matches!(i.def, InstanceKind::Item(d) if !tcx.is_mir_available(d));
        let fits = |p: &str| path == p || p.strip_suffix('*').is_some_and(|p| path.starts_with(p));
        let listed = self.table.iter().filter(|(p, _)| match p.strip_prefix('!') {
            Some(p) => fits(p),
            None => !has_body && fits(p),
        }).max_by_key(|(p, _)| p.trim_start_matches('!').len()).map(|(_, w)| w.clone());
        if let Some(what) = listed {
            for w in what {
                match w.as_str() {
                    "nothing" => {}
                    "format" => self.edge(node, Node::Format),
                    "drop-dyn" => self.edge(node, Node::DropDyn(None)),
                    _ => self.does(node, w),
                }
            }
            return;
        }
        if matches!(i.def, InstanceKind::Intrinsic(_) | InstanceKind::LlvmIntrinsic(_)) {
            if path.ends_with("::abort") {
                self.does(node, "Abort");
            }
            return;
        }
        if matches!(i.def, InstanceKind::Item(d) if !tcx.is_mir_available(d)) {
            let kind = if tcx.is_foreign_item(id) { "C" } else { "no body" };
            return self.does(node, format!("? {kind}: {path}"));
        }
        let body = tcx.instance_mir(i.def);
        let ends = self.ends(body);
        for (b, block) in mir::traversal::mono_reachable(body, tcx, i) {
            if block.is_cleanup {
                continue;
            }
            // a message written on the way to an abort is part of the abort
            if ends.contains(&b) {
                self.does(node, "Abort");
                continue;
            }
            for s in &block.statements {
                if let StatementKind::Assign(assign) = &s.kind {
                    self.value(node, i, body, &assign.1);
                }
            }
            self.end(node, i, body, block.terminator());
        }
    }

    /// The blocks from which every way leads to the end of the program. A loop
    /// that never ends isn't one, nor is a call of any other function that
    /// doesn't return.
    fn ends(&self, body: &mir::Body<'tcx>) -> HashSet<mir::BasicBlock> {
        let mut ends = HashSet::new();
        loop {
            let before = ends.len();
            for (b, block) in body.basic_blocks.iter_enumerated() {
                let end = match &block.terminator().kind {
                    TerminatorKind::Call { func, target: None, .. } => {
                        func.const_fn_def().is_some_and(|(d, _)| {
                            let path = self.path(d);
                            path.starts_with("core::panicking::") || path == "std::process::abort" || path == "core::intrinsics::abort"
                        })
                    }
                    TerminatorKind::Call { target: Some(t), .. } | TerminatorKind::Drop { target: t, .. } | TerminatorKind::Assert { target: t, .. } | TerminatorKind::Goto { target: t, .. } => ends.contains(t),
                    TerminatorKind::SwitchInt { targets, .. } => targets.all_targets().iter().all(|t| ends.contains(t)),
                    _ => false,
                };
                if end {
                    ends.insert(b);
                }
            }
            if ends.len() == before {
                return ends;
            }
        }
    }

    fn formats(&self, t: Ty<'tcx>) -> bool {
        let ty::FnPtr(sig, _) = t.kind() else { return false };
        sig.skip_binder().inputs_and_output.get(1).and_then(|t| t.builtin_deref(true)).and_then(|t| t.ty_adt_def()).is_some_and(|d| self.path(d.did()) == "core::fmt::Formatter")
    }

    fn key(&self, parts: &'tcx ty::List<Ty<'tcx>>) -> Ty<'tcx> {
        let t = Ty::new_tup(self.tcx, parts);
        self.tcx.erase_and_anonymize_regions(t.fold_with(&mut ty::BottomUpFolder { tcx: self.tcx, ty_op: |t| t, lt_op: |_| self.tcx.lifetimes.re_erased, ct_op: |c| c }))
    }

    /// A function whose address is taken.
    fn point(&mut self, i: Instance<'tcx>) {
        let tcx = self.tcx;
        let id = i.def_id();
        // `FnOnce` of a closure is a function of its own around the closure
        let once = matches!(i.def, InstanceKind::Shim(ty::ShimKind::ClosureOnce { .. })).then(|| i.args.type_at(0));
        let sig = if let Some(ty::Closure(_, a)) = once.map(|t| t.kind()) {
            tcx.signature_unclosure(a.as_closure().sig(), rustc_hir::Safety::Safe)
        } else if tcx.is_closure_like(id) {
            // `FnOnce` of a closure that captures nothing has the closure as its first argument
            let ty::Closure(_, a) = tcx.type_of(id).instantiate(tcx, i.args).skip_norm_wip().kind() else { return };
            tcx.signature_unclosure(a.as_closure().sig(), rustc_hir::Safety::Safe)
        } else {
            tcx.fn_sig(id).instantiate(tcx, i.args).skip_norm_wip()
        };
        let parts = tcx.normalize_erasing_regions(self.env(), ty::Unnormalized::new(sig.skip_binder().inputs_and_output));
        let key = self.key(parts);
        self.pointers.insert((i, key));
    }

    fn at<T: ty::TypeFoldable<TyCtxt<'tcx>>>(&self, i: Instance<'tcx>, x: T) -> T {
        i.instantiate_mir_and_normalize_erasing_regions(self.tcx, self.env(), EarlyBinder::bind(self.tcx, x))
    }

    fn end(&mut self, node: Node<'tcx>, i: Instance<'tcx>, body: &mir::Body<'tcx>, end: &mir::Terminator<'tcx>) {
        let tcx = self.tcx;
        match &end.kind {
            TerminatorKind::Call { func, args, .. } | TerminatorKind::TailCall { func, args, .. } => {
                args.iter().for_each(|a| self.operand(node, i, &a.node));
                self.operand(node, i, func);
                let t = self.at(i, func.ty(body, tcx));
                match t.kind() {
                    ty::FnDef(d, a) => match Instance::try_resolve(tcx, self.env(), *d, a.no_bound_vars().unwrap()) {
                        Ok(Some(to)) => self.edge(node, Node::Fn(to)),
                        _ => self.does(node, format!("? unresolved: {}", self.path(*d))),
                    },
                    // one from outside Rust
                    ty::FnPtr(_, header) if !header.abi().is_rustic_abi() => self.does(node, "calls Proverb"),
                    ty::FnPtr(sig, _) => {
                        let key = self.key(sig.skip_binder().inputs_and_output);
                        self.edge(node, Node::Pointer(key));
                    }
                    _ => self.does(node, "? call"),
                }
            }
            TerminatorKind::Drop { place, .. } => {
                let t = self.at(i, place.ty(body, tcx).ty);
                self.dropped(node, t);
            }
            TerminatorKind::Assert { .. } => self.does(node, "Abort"),
            TerminatorKind::InlineAsm { .. } => self.does(node, "? asm"),
            _ => {}
        }
    }

    fn value(&mut self, node: Node<'tcx>, i: Instance<'tcx>, body: &mir::Body<'tcx>, v: &Rvalue<'tcx>) {
        let tcx = self.tcx;
        match v {
            Rvalue::Cast(kind, x, to) => {
                self.operand(node, i, x);
                let from = self.at(i, x.ty(body, tcx));
                match kind {
                    CastKind::PointerCoercion(PointerCoercion::Unsize, _) => {
                        let to = self.at(i, *to);
                        self.unsized_(node, from, to);
                    }
                    CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _) => {
                        if let ty::FnDef(d, a) = from.kind()
                            && let Some(f) = Instance::resolve_for_fn_ptr(tcx, self.env(), *d, a.no_bound_vars().unwrap())
                        {
                            self.point(f);
                        }
                    }
                    CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_), _) => {
                        if let ty::Closure(d, a) = from.kind() {
                            self.point(Instance::resolve_closure(tcx, *d, *a, ty::ClosureKind::FnOnce));
                        }
                    }
                    // `format_args!` does this; `Format` stands for calls of those
                    CastKind::Transmute if to.is_fn_ptr() && !self.formats(*to) => self.does(node, "? made a function pointer from bytes"),
                    _ => {}
                }
            }
            Rvalue::ThreadLocalRef(_) => self.does(node, "Globals"),
            Rvalue::Use(x, ..) | Rvalue::Repeat(x, _) | Rvalue::UnaryOp(_, x) => self.operand(node, i, x),
            Rvalue::BinaryOp(_, xs) => {
                self.operand(node, i, &xs.0);
                self.operand(node, i, &xs.1);
            }
            Rvalue::Aggregate(_, xs) => xs.iter().for_each(|x| self.operand(node, i, x)),
            _ => {}
        }
    }

    /// Which types become a `dyn` in a cast of a pointer, also one in a struct.
    fn unsized_(&mut self, node: Node<'tcx>, from: Ty<'tcx>, to: Ty<'tcx>) {
        let tcx = self.tcx;
        match (from.kind(), to.kind()) {
            (_, ty::Dynamic(of, _)) => {
                // `io::Write::write_fmt` formats into a type of its own, which only
                // the formatting that it starts can reach
                if let ty::Adt(d, a) = from.kind() && self.path(d.did()).contains("default_write_fmt::") {
                    let _ = a;
                    let of = tcx.get_diagnostic_item(rustc_span::Symbol::intern("FmtWrite")).unwrap();
                    let m = tcx.associated_item_def_ids(of).iter().find(|m| tcx.item_name(**m).as_str() == "write_str").unwrap();
                    if let Ok(Some(i)) = Instance::try_resolve(tcx, self.env(), *m, tcx.mk_args(&[from.into()])) {
                        self.edge(node, Node::Fn(i));
                    }
                } else if !from.is_trait() {
                    self.made.insert((from, of.principal_def_id()));
                }
            }
            (ty::Ref(_, a, _) | ty::RawPtr(a, _), ty::Ref(_, b, _) | ty::RawPtr(b, _)) => self.unsized_(node, *a, *b),
            (ty::Adt(a, x), ty::Adt(b, y)) if a == b => {
                for (s, t) in x.types().zip(y.types()) {
                    if s != t {
                        self.unsized_(node, s, t);
                    }
                }
            }
            _ => {
                let _ = tcx;
            }
        }
    }

    /// A constant may hold functions, and types made into a `dyn`.
    fn operand(&mut self, node: Node<'tcx>, i: Instance<'tcx>, x: &mir::Operand<'tcx>) {
        let mir::Operand::Constant(c) = x else { return };
        let c = self.at(i, c.const_);
        if c.has_non_region_param() || matches!(c.ty().kind(), ty::FnDef(..)) {
            return;
        }
        match c.eval(self.tcx, self.env(), rustc_span::DUMMY_SP) {
            Ok(ConstValue::Scalar(Scalar::Ptr(p, _))) => self.alloc(node, p.provenance.alloc_id()),
            Ok(ConstValue::Indirect { alloc_id, .. } | ConstValue::Slice { alloc_id, .. }) => self.alloc(node, alloc_id),
            _ => {}
        }
    }

    fn alloc(&mut self, node: Node<'tcx>, id: AllocId) {
        let tcx = self.tcx;
        match tcx.global_alloc(id) {
            GlobalAlloc::Static(d) => {
                // one that can change
                let t = tcx.type_of(d).instantiate_identity().skip_norm_wip();
                if tcx.is_mutable_static(d) || !t.is_freeze(tcx, self.env()) {
                    self.does(node, "Globals");
                }
                if self.allocs.insert(id) && !tcx.is_foreign_item(d)
                    && let Ok(a) = tcx.eval_static_initializer(d)
                {
                    a.inner().provenance().ptrs().values().for_each(|p| self.alloc(node, p.alloc_id()));
                }
            }
            GlobalAlloc::Function { instance } => self.point(instance),
            GlobalAlloc::VTable(t, of) => {
                self.made.insert((t, of.principal_def_id()));
            }
            GlobalAlloc::Memory(a) => {
                // the static behind a pointer counts for each function that has it
                a.inner().provenance().ptrs().values().for_each(|p| self.alloc(node, p.alloc_id()));
            }
            _ => {}
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if std::env::var_os("RUST_EFFECTS").is_some() {
        // cargo runs `rust-effects rustc <arguments>`
        let mut to = args[1..].to_vec();
        to.push("-Zalways-encode-mir".into());
        let name = args.iter().position(|a| a == "--crate-name").map(|i| args[i + 1].clone()).unwrap_or_default();
        if !name.ends_with("_shim") {
            exit(Command::new(&to[0]).args(&to[1..]).status().unwrap().code().unwrap_or(1));
        }
        rustc_driver::compiler_entrypoint(&to, &mut Ask);
        return;
    }
    let status = Command::new("cargo")
        .args(["check", "--release", "--quiet", "--manifest-path"])
        .arg(format!("{}/rust/shim/Cargo.toml", args[1]))
        .args(["--target-dir", &args[2]])
        .env("RUSTC_BOOTSTRAP", "1")
        .env("RUST_EFFECTS", "1")
        .env("RUSTC_WRAPPER", std::env::current_exe().unwrap())
        .status().unwrap();
    exit(status.code().unwrap_or(1));
}
