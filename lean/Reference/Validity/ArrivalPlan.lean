import Reference.Validity.ArrivalMerge
import Reference.Validity.Traversal

/-! A missing arrival is a branch that left before the join. Cleanup is
attached statically to each reaching predecessor, without testing a flag
in the continuation. The shape projection forgets contents, not holes. -/
namespace Reference.Validity.ArrivalPlan
open ArrivalShape ArrivalMerge ScopeEnd

-- spec: values.open.join
abbrev Edges := List (Option Shape)

-- spec: values.open.join
def arriving (xs : Edges) := xs.filterMap id

-- spec: values.open.join
theorem present (xs : Edges) (s : Shape) : s ∈ arriving xs ↔ some s ∈ xs := by
  simp [arriving,List.mem_filterMap]

-- spec: values.open.join
inductive Cleanup where
  | skip | supplied | own
  deriving DecidableEq

-- spec: values.open.join
structure Plan where
  result : Option Shape
  edges : List Cleanup

-- spec: values.open.join
def emit (d : Duty) (s : Option Shape) (e : Option Shape) : Cleanup :=
  match d,s,e with
  | .supplied,some .moved,some .whole => .supplied
  | .own,some .moved,some .whole => .own
  | _,_,_ => .skip

-- spec: values.open.join
def Owes (d : Duty) (s : Option Shape) (e : Option Shape) (c : Cleanup) :=
  (c = .own ↔ d = .own ∧ s = some .moved ∧ e = some .whole) ∧
  (c = .supplied ↔ d = .supplied ∧ s = some .moved ∧ e = some .whole)

-- spec: values.open.join
theorem due (d : Duty) (s e : Option Shape) (c : Cleanup) :
    emit d s e = c ↔ Owes d s e c := by
  unfold emit
  split
  · cases c <;> simp [Owes]
  · cases c <;> simp [Owes]
  · rename_i first second
    have ns : ¬ (d = .supplied ∧ s = some .moved ∧ e = some .whole) :=
      fun h => first h.1 h.2.1 h.2.2
    have no : ¬ (d = .own ∧ s = some .moved ∧ e = some .whole) :=
      fun h => second h.1 h.2.1 h.2.2
    simp only [Owes,ns,no]
    cases c <;> simp

-- spec: values.open.join
theorem per_edge (d : Duty) (s : Option Shape) (xs : Edges) (cs : List Cleanup) :
    xs.map (emit d s) = cs ↔ Each (Owes d s) xs cs := by
  induction xs generalizing cs with
  | nil =>
    exact ⟨fun h => h ▸ Each.nil,fun h => by cases h; rfl⟩
  | cons x xs ih =>
    constructor
    · rintro rfl
      exact .cons ((due ..).mp rfl) ((ih _).mp rfl)
    · intro h
      cases h with
      | cons hx hs => rw [List.map_cons,(due ..).mpr hx,(ih _).mpr hs]

variable (p : Policy)

-- spec: values.open.join
def check (xs : Edges) : Except Error Plan := do
  let out ← merge p (arriving xs)
  return ⟨out,xs.map (emit p.duty out)⟩

-- spec: values.open.join
def Valid (xs : Edges) (out : Plan) :=
  Rule p (arriving xs) out.result ∧ Each (Owes p.duty out.result) xs out.edges

-- spec: values.open.join
theorem checked (xs : Edges) (out : Plan) : check p xs = .ok out ↔ Valid p xs out := by
  rcases out with ⟨s,cs⟩
  simp only [Valid,← merged,← per_edge,check,bind_ok,pure,Except.pure,Except.ok.injEq,
    Plan.mk.injEq]
  constructor
  · rintro ⟨_,h,rfl,k⟩; exact ⟨h,k⟩
  · exact fun ⟨h,k⟩ => ⟨_,h,rfl,k⟩

-- spec: values.open.join
theorem refused (xs : Edges) (e : Error) :
    check p xs = .error e ↔ Reject p (arriving xs) e := by
  rw [← rejected,check]
  cases merge p (arriving xs) <;> simp [bind,Except.bind,pure,Except.pure]

-- spec: values.open.join
def stage : Stage Edges Plan Error :=
  ⟨Valid p,fun xs => Reject p (arriving xs),check p,checked p,refused p⟩

end Reference.Validity.ArrivalPlan
