import Reference.Validity.BundleExit
import Reference.Validity.LoanRestore

/-! A path supplies the typed state of the aliased place at the first boundary. A returned place must be initialized now, even though its hold and final observations pass to the caller. Closing the typed tree is distinct from releasing the group. -/
namespace Reference.Validity.BundleWhole
open BundleExit BundleExtent ScopeEnd LoanRestore

variable {V : Type}

-- spec: values.alias.whole
structure Path (V : Type) where
  events : List Event
  current : Tree V

-- spec: values.alias.whole
structure Out (V : Type) where
  plan : Plan
  tree : Tree V

variable (key block : Nat)

-- spec: values.alias.whole
def ending (p : Path V) := schedule key (.block block) p.events

-- spec: values.alias.whole
def use : End → ImplicitPack.Use
  | .transfer => .result
  | _ => .borrow

-- spec: values.alias.whole
def closedTree (e : End) (t : Tree V) :=
  Prod.snd <$> ImplicitPack.close ⟨use e,t⟩

-- spec: values.alias.whole
theorem packed (e : End) (t out : Tree V) :
    closedTree e t = .ok out ↔ ImplicitPack.Closes ⟨use e,t⟩ (use e,out) := by
  rw [closedTree,← ImplicitPack.closed]
  unfold ImplicitPack.close
  dsimp only
  cases ImplicitPack.pack t <;> simp [map_ok]

-- spec: values.alias.whole
theorem ordinary_path (t out : Tree V) :
    closedTree .release t = .ok out ↔ Released (.ordinary t) out := by
  rw [packed,← released,ordinary]
  rfl

-- spec: values.alias.whole
def Good (p : Path V) (o : Out V) :=
  Correct key (.block block) p.events o.plan ∧
    match o.plan.outcome with
    | .pending => p.current = o.tree
    | e => ImplicitPack.Closes ⟨use e,p.current⟩ (use e,o.tree)

-- spec: values.alias.whole
def check (p : Path V) : Except Unit (Out V) :=
  let plan := ending key block p
  match plan.outcome with
  | .pending => .ok ⟨plan,p.current⟩
  | e => Out.mk plan <$> closedTree e p.current

-- spec: values.alias.whole
theorem checked (p : Path V) (o : Out V) :
    check key block p = .ok o ↔ Good key block p o := by
  cases o with
  | mk plan t =>
    simp only [check,Good,← planned,ending]
    cases eq : (schedule key (.block block) p.events).outcome <;>
      simp only [map_ok,Out.mk.injEq,Except.ok.injEq,packed] <;>
      constructor
    all_goals
      first
      | rintro ⟨_,h,rfl,rfl⟩; rw [eq]; exact ⟨rfl,h⟩
      | rintro ⟨rfl,h⟩; rw [eq] at h; exact ⟨_,h,rfl,rfl⟩
      | rintro ⟨rfl,h⟩; rw [eq] at h; exact ⟨rfl,h⟩
      | rintro ⟨rfl,h⟩; rw [eq]; exact ⟨rfl,h⟩

-- spec: values.alias.whole
def stage (V : Type) := Stage.ofDecision (check (V := V) key block)
  (Good key block) (checked key block)

-- spec: values.alias.whole
theorem boundary_whole (ok : Good key block p o) (endNow : o.plan.outcome ≠ .pending) :
    ScopeReturn.Whole o.tree := by
  have h := ok.2
  cases eq : o.plan.outcome with
  | pending => exact (endNow eq).elim
  | release | transfer =>
    rw [eq] at h
    obtain ⟨d,v,he,_⟩ := ImplicitPack.restored h
    exact ⟨d,v,congrArg Prod.snd he⟩

-- spec: values.alias.whole
theorem missing (p : Path V) (bad : Inside .moved p.current) :
    (stage key block V).check p = .error () ↔ (ending key block p).outcome ≠ .pending := by
  rw [Stage.errors]
  constructor
  · intro no eq
    have a := (planned key (.block block) p.events (ending key block p)).mp rfl
    refine no ⟨⟨ending key block p,p.current⟩,a,?_⟩
    simp only [eq]
  · rintro neq ⟨o,a,b⟩
    have plan : ending key block p = o.plan := (planned ..).mpr a
    rw [← plan] at b
    cases eq : (ending key block p).outcome with
    | pending => exact neq eq
    | release | transfer =>
      rw [eq] at b
      obtain ⟨v,h,_⟩ := b
      exact (ImplicitPack.initialized _).mp ⟨v,h⟩ bad

-- spec: values.alias.whole
def allPaths (V : Type) :=
  Stage.ofDecision (fun ps : List (Path V) => ps.mapM (check key block))
    (Each (Good key block))
    (fun ps => traverse _ _ ps (fun _ _ => checked key block _))

-- spec: values.alias.whole
theorem every_exit {ps : List (Path V)} (ok : (allPaths key block V).check ps = .ok os)
    (m : p ∈ ps) (atEnd : (ending key block p).outcome ≠ .pending) :
    ∃ o ∈ os, Good key block p o ∧ ScopeReturn.Whole o.tree := by
  have h : Each (Good key block) ps os := (Stage.accepts ..).mp ok
  suffices ∃ o ∈ os, Good key block p o by
    obtain ⟨o,g,v⟩ := this
    exact ⟨o,g,v,boundary_whole _ _ v (by rw [← (planned ..).mpr v.1]; exact atEnd)⟩
  clear ok
  induction h with
  | nil => cases m
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨_,List.mem_cons_self,a⟩
    · obtain ⟨_,g,v⟩ := ih n
      exact ⟨_,List.mem_cons_of_mem _ g,v⟩

end Reference.Validity.BundleWhole
