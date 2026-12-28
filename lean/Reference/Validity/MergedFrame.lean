import Reference.Validity.MergedOrigin

/-! One call after normalizing the parameter types. The children of a
written node have already been reduced. Reserve every written root
before installing the declaration scopes and solving omitted entries. -/
namespace Reference.Validity.MergedFrame
open BorrowPaths BorrowSource BorrowSearch MergedScope MergedShape MergedOperand MergedOrigin
open BorrowReserve (Apart)
open MergedPlace (Path)

-- spec: perm.merged
abbrev Decl := Header × Path

-- spec: perm.merged
def install (e : Env) (d : Decl) := (project e d.1.1 d.1.2 d.2).body

-- spec: perm.merged
def Installed (e : Env) (d : Decl) (s : Scope) :=
  ∃ f, Opens e d.1.1 d.1.2 f ∧ (f d.2).body = s

-- spec: perm.merged
theorem installed (e : Env) (ds : List Decl) (ss : List Scope) :
    ds.map (install e) = ss ↔ Align (Installed e) ds ss := by
  have eq (d : Decl) (s : Scope) : install e d = s ↔ Installed e d s := by
    simp only [Installed,← projected]; simp [install]
  constructor
  · rintro rfl
    induction ds with
    | nil => exact .nil
    | cons d ds ih => exact .cons ((eq ..).mp rfl) ih
  · intro h; induction h with
    | nil => rfl
    | cons ok _ ih => rw [List.map_cons,(eq ..).mpr ok,ih]

-- spec: perm.merged
theorem ready (e : Env) (ds : List Decl) : Ready e (gather (ds.map (install e))) := by
  apply gathered; intro s m
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
  exact (formed (opened ..) _).1

-- spec: perm.merged
def context (e : Env) (ds : List Decl) := frame e (gather (ds.map (install e)))

-- spec: perm.merged
abbrev Entry := Header × Option Node

-- spec: perm.merged
inductive Accepts : Entry → Option Item → Prop where
  | missing : Accepts (h,none) none
  | written : Forms h a v → Accepts (h,some a) (some (h,v))

-- spec: perm.merged
def prepare : Entry → Except Unit (Option Item)
  | (_,none) => .ok none
  | (h,some a) => (reduce h a).map (fun v => some (h,v))

-- spec: perm.merged
theorem prepared (x : Entry) (g : Option Item) :
    prepare x = .ok g ↔ Accepts x g := by
  constructor
  · rcases x with ⟨h,_|n⟩
    · intro e; cases e; exact .missing
    · rw [prepare]
      cases eq : reduce h n <;> intro e <;> cases e
      exact .written ((reduced ..).mp eq)
  · intro ok; cases ok with
    | missing => rfl
    | written h => rw [prepare,(reduced ..).mpr h]; rfl

-- spec: perm.merged fn.contract.sugar
def requests (xs : List Entry) := block 0 (xs.map (fun x =>
  if x.2.isSome then (x.1.1,.tuple []) else x.1))

-- spec: perm.merged
def protect (e : Env) (actuals : List (Option Item)) :=
  { e with reserved := (actuals.filterMap id).map operand ++ e.reserved }

-- spec: perm.merged
structure Output where
  actuals : List (Option Item)
  found : List Binding

-- spec: perm.merged
def Valid (e : Env) (ds : List Decl) (xs : List Entry) (out : Output) :=
  let env := protect e out.actuals
  Align Accepts xs out.actuals ∧ env.reserved.Pairwise Apart ∧
    ∃ ss, Align (Installed env) ds ss ∧
      MergedLookup.Valid (frame env (gather ss)) (requests xs) out.found

-- spec: perm.merged
def run (e : Env) (ds : List Decl) (xs : List Entry) : Except Unit Output :=
  match xs.mapM prepare with
  | .error _ => .error ()
  | .ok actuals =>
    let env := protect e actuals
    if BorrowReserve.check env.reserved then
      (MergedLookup.solve (context env ds) (requests xs)).map (Output.mk actuals)
    else .error ()

-- spec: perm.merged
theorem valid (e : Env) (ds : List Decl) (xs : List Entry) (out : Output) :
    run e ds xs = .ok out ↔ Valid e ds xs out := by
  rcases out with ⟨gs,bs⟩
  simp only [Valid,← aligned prepared,← BorrowReserve.checked,← installed,← MergedLookup.solved]
  constructor
  · rw [run]
    cases h : xs.mapM prepare with
    | error => intro a; cases a
    | ok ys =>
      simp only
      split
      · rename_i good
        cases t : MergedLookup.solve (context (protect e ys) ds) (requests xs) <;>
          intro a <;> cases a
        exact ⟨rfl,good,_,rfl,t⟩
      · intro a; cases a
  · rintro ⟨mapped,ok,_,rfl,done⟩
    simp [run,mapped,ok,context,done,Except.map]

-- spec: perm.merged
def stage (e : Env) (ds : List Decl) := Stage.ofDecision (run e ds) (Valid e ds) (valid e ds)

-- spec: perm.merged perm.tuple.parts fn.contract.sugar
theorem complete (ok : run e ds xs = .ok out) :
    Align Accepts xs out.actuals ∧ (protect e out.actuals).reserved.Pairwise Apart ∧
    out.found.map Binding.need = requests xs ∧
    out.found.Pairwise (fun a b => Compatible b a) ∧
    ∀ b ∈ out.found, ∃ p, e.id p = b.place ∧ e.allowed b.need.kind p = true ∧
      ∀ a ∈ (protect e out.actuals).reserved, BorrowReserve.Free b.need.kind p a := by
  obtain ⟨gs,ap,_,chosen,yes⟩ := (valid ..).mp ok
  cases (installed ..).mpr chosen
  exact ⟨gs,ap,MergedLookup.in_order yes,MergedLookup.safe yes,
    fun b m => protected_call (ready _ ds) ((MergedLookup.solved ..).mpr yes) m⟩

-- spec: perm.merged
theorem written_keys (ok : run e ds xs = .ok out)
    (children : ∀ z ∈ xs, ∀ a, z.2 = some a → ∀ x ∈ inputs a, Built x)
    (m : some x ∈ out.actuals) (addr : Path → Nat) :
    (MergedRuntime.written addr x.2).map Prod.snd = PermissionParts.parts x.1.2 := by
  obtain ⟨z,h,step⟩ := BorrowSafety.prior (complete ok).1 m
  cases step with
  | written f => exact MergedRuntime.explicit_keys (.node f (children _ h _ rfl)) addr

end Reference.Validity.MergedFrame
