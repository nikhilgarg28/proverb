import Reference.Validity.PartReturn

/-! The store projects to one whole root. Each historical fact is
a relation on the terms it originally observed. A monotonically
increasing local supply is disjoint from the input by well-scoping.
No old observation is substituted by the result of a write. -/
namespace Reference.Validity.PartState
open PartWrite PartContent PartReturn

-- spec: core.check.call.part
structure Fact where
  predicate : Nat
  args : List Expr

-- spec: core.check.call.part
structure State where
  root : Expr
  fresh : Nat
  facts : List Fact

-- spec: core.check.call.part
structure Request where
  ty : Nat
  path : List Step

-- spec: core.check.call.part
structure Output where
  state : State
  binding : Binding

-- spec: core.check.call.part
def change (s : State) (q : Request) : Except Unit Output := do
  let p ← PartWrite.put (.var s.fresh) s.root q.path
  .ok ⟨⟨p,s.fresh+1,s.facts⟩, bindLast q.ty s.fresh q.path.getLast?⟩

-- spec: core.check.call.part
def Changed (s : State) (q : Request) (o : Output) :=
  Writes (.var s.fresh) s.root q.path o.state.root ∧
  o.state.fresh = s.fresh + 1 ∧ o.state.facts = s.facts ∧
  Binds q.ty s.fresh q.path.getLast? o.binding

-- spec: core.check.call.part
theorem changed (s : State) (q : Request) (o : Output) :
    change s q = .ok o ↔ Changed s q o := by
  simp only [change,bind_ok,written,Except.ok.injEq,Changed,← bound]
  constructor
  · rintro ⟨_,w,rfl⟩; exact ⟨w,rfl,rfl,rfl⟩
  · rcases o with ⟨⟨p,k,f⟩,ty⟩
    simp only
    rintro ⟨w,rfl,rfl,rfl⟩; exact ⟨_,w,rfl⟩

-- spec: core.check.call.part
def stage (s : State) : Stage Request Output Unit :=
  Stage.ofDecision (change s) (Changed s) (changed s)

-- spec: core.check.call.part
def names : Expr → List Nat
  | .var k => [k]
  | .field p _ | .elements p | .index p _ | .interval p _ _ => names p
  | .put p _ v | .set p _ v | .splice p _ _ v => names p ++ names v

-- spec: core.check.call.part
def Earlier (k : Nat) (x : Expr) := ∀ n ∈ names x, n < k

-- spec: core.check.call.part
def Scoped (s : State) := Earlier s.fresh s.root ∧
  ∀ f ∈ s.facts, ∀ a ∈ f.args, Earlier s.fresh a

-- spec: core.check.call.part
theorem fresh {s : State} (h : Scoped s) :
    s.fresh ∉ names s.root ∧ ∀ f ∈ s.facts, ∀ x ∈ f.args, s.fresh ∉ names x :=
  ⟨fun m => Nat.lt_irrefl _ (h.1 _ m),
    fun f hf x hx m => Nat.lt_irrefl _ (h.2 f hf x hx _ m)⟩

-- spec: core.check.call.part
theorem old_field {k : Nat} {p : Expr} (g : Nat) (ok : Earlier k p) :
    Earlier k (field p g) := by
  induction p with
  | put p f x ih _ =>
    rw [field]
    split
    · exact fun n h => ok n (List.mem_append_right _ h)
    · exact ih (fun n h => ok n (List.mem_append_left _ h))
  | _ => exact ok

-- spec: core.check.call.part
theorem old_part {k : Nat} {p : Expr} (s : Step) (h : Earlier k p) :
    Earlier k (project p s) := by
  cases s with
  | field l => exact old_field l.index h
  | element n _ => cases n <;> exact h
  | range n a b =>
    rw [project,range]
    split <;> cases n <;> exact h

-- spec: core.check.call.part
theorem scope {k : Nat} {p z : Expr} {path : List Step}
    (w : Writes (.var k) p path z) (h : Earlier k p) : Earlier (k+1) z := by
  induction w with
  | terminal =>
    intro n m
    have eq := List.mem_singleton.mp m
    exact eq ▸ Nat.lt_succ_self _
  | @through s p path y z _ _ r ih =>
    have young := ih (old_part s h)
    have both : ∀ n ∈ names p ++ names y, n < k+1 := by
      intro n m
      rcases List.mem_append.mp m with l|r
      · exact Nat.lt_succ_of_lt (h n l)
      · exact young n r
    cases r with
    | covered => exact young
    | _ => exact both

-- spec: core.check.call.part
theorem preserves {s : State} {q : Request} {o : Output}
    (ok : change s q = .ok o) (h : Scoped s) :
    Scoped o.state ∧ o.state.facts = s.facts ∧ o.state.fresh = s.fresh+1 := by
  obtain ⟨w,k,f,_⟩ := (changed ..).mp ok
  refine ⟨?_,f,k⟩
  rw [Scoped,k,f]
  exact ⟨scope w h.1,fun x m a b n l => Nat.lt_succ_of_lt (h.2 x m a b n l)⟩

end Reference.Validity.PartState
