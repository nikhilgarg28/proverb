import Reference.Validity.JoinFactMerge
import Reference.Validity.AuxNormalize

/-! Turn the common-fact predicate into actual parameter positions.
Every available proposition comes from a finite origin. Use first
occurrence in the resolved input, independently of proof search. -/
namespace Reference.Validity.JoinCandidates
open JoinFactMerge JoinFactFresh JoinFactPath

-- spec: elab.join logic.facts.exits
def sources : Action → List Fact
  | .write _ => []
  | .learn _ p => [p]

-- spec: elab.join logic.facts.exits
def candidates (i : Top) (xs : List Edge) :=
  i.kept ++ i.before ++ xs.flatMap fun e => e.events.flatMap sources

-- spec: elab.join logic.facts.exits
theorem found (h : Establishes a p) : p ∈ sources a := by
  cases h <;> exact List.mem_cons_self

-- spec: elab.join logic.facts.exits
theorem covers (live : Live xs) (common : Common i scope xs p) :
    p ∈ candidates i xs := by
  obtain ⟨e,m,arrives⟩ := live
  rw [candidates,List.mem_append,List.mem_append]
  rcases common.2 e m arrives with ⟨h,_⟩ | ⟨newer,a,older,eq,g,_⟩
  · exact .inl (h.imp_right And.left)
  · refine .inr (List.mem_flatMap.mpr ⟨e,m,List.mem_flatMap.mpr ⟨a,?_,found g⟩⟩)
    rw [eq]; exact List.mem_append_right _ List.mem_cons_self

variable (i : Top) (scope : Scope)

-- spec: elab.join logic.facts.exits
def issue (xs : List Edge) : Option (List Fact) :=
  (merge i scope xs).map fun table =>
    AuxNormalize.retain [] ((candidates i xs).filter table)

-- spec: elab.join logic.facts.exits
inductive Select (xs : List Edge) : List Fact → List Fact → Prop where
  | nil : Select xs [] []
  | keep : Common i scope xs p → Select xs ps qs → Select xs (p::ps) (p::qs)
  | skip : ¬Common i scope xs p → Select xs ps qs → Select xs (p::ps) qs

-- spec: elab.join logic.facts.exits
theorem selected (xs : List Edge) (table : Table)
    (correct : ∀ p, table p = true ↔ Common i scope xs p) (ps qs : List Fact) :
    ps.filter table = qs ↔ Select i scope xs ps qs := by
  constructor
  · rintro rfl
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      rw [List.filter_cons]
      split <;> rename_i hit
      · exact .keep ((correct _).mp (by assumption)) ih
      · exact .skip (fun h => hit ((correct _).mpr h)) ih
  · intro h
    induction h with
    | nil => rfl
    | keep yes _ ih => rw [List.filter_cons,ite_eq_left ((correct _).mpr yes),ih]
    | skip no _ ih => rw [List.filter_cons,ite_eq_right (fun h => no ((correct _).mp h)),ih]

-- spec: elab.join logic.facts.exits
def Valid (xs : List Edge) : Option (List Fact) → Prop
  | none => ¬ Live xs
  | some ps => Live xs ∧ ∃ filtered,
      Select i scope xs (candidates i xs) filtered ∧ AuxNormalize.First [] filtered ps

-- spec: elab.join logic.facts.exits
theorem issued (xs : List Edge) (out : Option (List Fact)) :
    issue i scope xs = out ↔ Valid i scope xs out := by
  have h := (merged i scope xs _).mp rfl
  unfold issue
  cases eq : merge i scope xs with
  | none =>
    rw [eq] at h
    change ¬ Live xs at h
    cases out <;> simp [Valid,h]
  | some table =>
    rw [eq] at h
    obtain ⟨live,correct⟩ := h
    cases out <;> simp [Valid,live,← selected i scope xs table correct,← AuxNormalize.retained]

-- spec: elab.join logic.facts.exits
def stage : Stage (List Edge) (Option (List Fact)) Unit :=
  Stage.ofDecision (fun xs => Except.ok (ε := Unit) (issue i scope xs)) (Valid i scope)
    (by intro xs out; rw [Except.ok.injEq,issued])

-- spec: elab.join logic.facts.exits
theorem exactly (ok : Valid i scope xs (some ps)) (p : Fact) :
    p ∈ ps ↔ Common i scope xs p := by
  obtain ⟨live,filtered,sel,first⟩ := ok
  rw [AuxNormalize.contains first,← (selected i scope xs _ (collected i scope xs) _ _).mpr sel,
    List.mem_filter,collected]
  exact ⟨fun h => h.1.2,fun h => ⟨⟨covers live h,h⟩,by simp⟩⟩

-- spec: elab.join logic.facts.exits
theorem unique (ok : Valid i scope xs (some ps)) : ps.Nodup := by
  obtain ⟨_,_,_,first⟩ := ok
  exact AuxNormalize.unique first

end Reference.Validity.JoinCandidates
