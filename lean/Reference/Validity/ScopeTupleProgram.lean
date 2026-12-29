import Reference.Validity.ScopeTupleExpand

/-! Check a tuple implementation at one held place. Its complete output pairs the expanded calls with the nested tuple bindings. The cross-check against generic evidence is proved for every program, including trees of different depths on the two sides of a tuple. -/
namespace Reference.Validity.ScopeTupleProgram
open ScopeTupleTree ScopeTupleCall ScopeTupleLocate ScopeTupleExpand

-- spec: gen.scope.tuple core.check.enter.tuple
structure Output where
  calls : Code
  bindings : ScopeTupleResults.Result

variable (ctx : Context)

-- spec: gen.scope.tuple core.check.enter.tuple
def Valid (t : Tree Cell) (o : Output) :=
  Shaped (fun _ => True) t ∧ Expansion ctx (walk t) o.calls ∧
  ScopeTupleResults.Valid ctx.env (project part t) o.bindings

-- spec: gen.scope.tuple core.check.enter.tuple
def compile (ts : List (Tree Cell)) : Except Unit Output := do
  let t := Tree.tuple ts
  if permits (fun _ => true) t then
    let calls ← direct ctx (walk t)
    return ⟨calls,ScopeTupleResults.bind ctx.env (project part t)⟩
  else .error ()

-- spec: gen.scope.tuple core.check.enter.tuple
theorem compiled (ts : List (Tree Cell)) (o : Output) :
    compile ctx ts = .ok o ↔ Valid ctx (.tuple ts) o := by
  have arity := allowed (A := Cell) (fun _ => true) (fun _ => True) (fun _ => by simp)
  rcases o with ⟨calls,b⟩
  simp only [compile,guard_success,arity,bind_ok,equivalent,pure,Except.pure,Except.ok.injEq,Output.mk.injEq,
    Valid,ScopeTupleResults.bound]
  exact and_congr_right fun _ => ⟨by rintro ⟨_,h,rfl,g⟩; exact ⟨h,g⟩,
    fun h => ⟨_,h.1,rfl,h.2⟩⟩

-- spec: gen.scope.tuple core.check.enter.tuple
def stage := Stage.ofDecision (compile ctx) (fun ts => Valid ctx (.tuple ts)) (compiled ctx)

variable {ctx}

-- spec: gen.scope.tuple core.check.enter.tuple
theorem leaf (ok : Valid ctx t o) (pos : At t ns x) :
    Opens ctx (ns,x) ∧ Closes ctx (ns,x) :=
  (canonical _ ok.2.1).1 _ ((located ..).mpr pos)

-- spec: gen.scope.tuple core.check.enter.tuple
theorem supplied (ok : Valid ctx t o) (m : x ∈ leaves t) :
    ScopeTupleDerive.Supplies ctx.scope x.type (chosen x) := by
  rw [← ScopeTupleLocate.order] at m
  obtain ⟨⟨n,y⟩,mem,rfl⟩ := List.mem_map.mp m
  exact ((canonical _ ok.2.1).1 _ mem).1.1

-- spec: gen.scope.tuple core.check.enter.tuple
theorem derives (h : Shaped (fun (_ : Cell) => True) t)
    (p : ∀ x ∈ leaves t, ScopeTupleDerive.Supplies env x.type (chosen x)) :
    ScopeTupleDerive.Valid env (project Cell.type t) (project chosen t) := by
  induction h with
  | leaf a =>
    rw [project,project]
    have ok := p _ (by rw [leaves]; exact List.mem_singleton_self _)
    refine ⟨.leaf ⟨_,ok⟩,?_⟩
    rw [project,ScopeTupleDerive.evidence,ok.1]; rfl
  | @tuple ts length _ ih =>
    have sub (t : Tree Cell) (m : t ∈ ts) := ih t m (fun x mem =>
      p x (by rw [leaves]; exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem m,mem⟩))
    rw [project,project]
    refine ⟨.tuple (by simpa using length) ?_,?_⟩
    · intro x mem
      obtain ⟨y,w,rfl⟩ := List.mem_map.mp mem
      exact (sub y w).1
    · rw [project,List.map_map]
      exact congrArg Tree.tuple (List.map_congr_left (fun x m => (sub x m).2))

-- spec: gen.scope.tuple core.check.enter.tuple
theorem generic (ok : Valid ctx (.tuple ts) o) :
    (ScopeTupleDerive.builtin ctx.scope (ts.map (project Cell.type))).check (.bound .shared) =
      .ok (project chosen (.tuple ts)) := by
  rw [Stage.accepts]
  have bound := derives ok.1 (fun _ => supplied ok)
  rw [project] at bound
  exact ⟨rfl,bound⟩

-- spec: gen.scope.tuple core.check.enter.tuple
theorem contract (ok : Valid ctx t o) (pos : At t ns x) :
    let p := part x
    At o.bindings.keys ns p.key ∧ At o.bindings.inside ns (ctx.env.inside p.id p.key) ∧
    At o.bindings.values ns p.value ∧ At o.bindings.held ns (ctx.env.held p.id p.key) ∧
    At o.bindings.facts ns (.entered p.id p.key p.self p.value) :=
  (ScopeTupleResults.at_slot _ ok.2.2 (position part pos)).2

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem exit (ok : Valid ctx t o) (pos : At t ns x) :
    let p := part x
    x.stop.key = p.key ∧ x.stop.self.name = ctx.name ns ∧
    ∃ rest, EntryValue.Pass (ctx.env.held p.id p.key)
      (ctx.env.copyable (ctx.env.held p.id p.key)) x.stop.payment rest := by
  obtain ⟨a,b⟩ := leaf ok pos
  obtain ⟨k,_,paid⟩ := ScopeTupleCall.paid a b
  obtain ⟨_,v⟩ := b
  exact ⟨k,congrArg EntryMethod.Receiver.name (v.1.2.1.trans (emits a).1),paid⟩

end Reference.Validity.ScopeTupleProgram
