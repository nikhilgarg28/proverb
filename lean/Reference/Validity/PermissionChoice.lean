import Reference.Validity.PermissionNotation

/-! Choose one eligible occurrence after all generic arguments are
fixed. The input scope is newest first. Each place carries a resolved
permission type, with rigid identities for unevaluated indices.
Eligibility is supplied by the mode and place checks at this point.
No expression solver or unification variable enters the search. -/
namespace Reference.Validity.PermissionChoice
open PermissionType PermissionNotation

-- spec: perm.find fn.contract.find fn.contract.find.choice
structure Candidate where
  place : Nat
  named : Bool
  type : Ty

-- spec: perm.find fn.contract.find fn.contract.find.choice
structure Scope where
  recent : List Candidate
  eligible : Candidate → Bool

-- spec: perm.find fn.contract.find fn.contract.find.choice
def Fits (s : Scope) (t : Ty) (x : Candidate) :=
  x.type = t ∧ s.eligible x = true

-- spec: perm.find fn.contract.find fn.contract.find.choice
def test (s : Scope) (t : Ty) (x : Candidate) :=
  decide (code x.type = code t) && s.eligible x

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem exact_type (s : Scope) (t : Ty) (x : Candidate) :
    test s t x = true ↔ Fits s t x := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr ⟨faithful _ _,congrArg code⟩ Iff.rfl

-- spec: perm.find fn.contract.find fn.contract.find.choice
inductive First (P : Candidate → Prop) : List Candidate → Candidate → Prop where
  | now : P x → First P (x :: xs) x
  | later : ¬ P y → First P xs x → First P (y :: xs) x

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem first {p : Candidate → Bool} {P : Candidate → Prop}
    (ok : ∀ x, p x = true ↔ P x) (xs : List Candidate) (x : Candidate) :
    xs.find? p = some x ↔ First P xs x := by
  induction xs with
  | nil => constructor <;> intro h <;> cases h
  | cons y ys ih =>
    rw [List.find?_cons]
    split
    · rename_i h
      have yes := (ok _).mp h
      constructor
      · rintro e; cases e; exact .now yes
      · intro e; cases e with
        | now => rfl
        | later no => exact False.elim (no yes)
    · rename_i h
      have no : ¬ P y := fun e => Bool.false_ne_true (h.symm.trans ((ok _).mpr e))
      exact ⟨fun e => .later no (ih.mp e),by
        intro e; cases e with
        | now yes => exact False.elim (no yes)
        | later _ tail => exact ih.mpr tail⟩

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem occurrence (h : First P xs x) : x ∈ xs ∧ P x := by
  induction h with
  | now yes => exact ⟨List.mem_cons_self ..,yes⟩
  | later _ _ ih => exact ⟨List.mem_cons_of_mem _ ih.1,ih.2⟩

-- spec: perm.find fn.contract.find fn.contract.find.choice
def unnamedTest (s : Scope) (t : Ty) (x : Candidate) := !x.named && test s t x

-- spec: perm.find fn.contract.find fn.contract.find.choice
def Anonymous (s : Scope) (t : Ty) (x : Candidate) := x.named = false ∧ Fits s t x

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem unnamed (s : Scope) (t : Ty) (x : Candidate) :
    unnamedTest s t x = true ↔ Anonymous s t x := by simp [unnamedTest,Anonymous,exact_type]

-- spec: perm.find fn.contract.find fn.contract.find.choice
def choose (s : Scope) (t : Ty) : Option Candidate :=
  match s.recent.find? (unnamedTest s t) with
  | some x => some x
  | none => s.recent.find? (test s t)

-- spec: perm.find fn.contract.find fn.contract.find.choice
inductive Chooses (s : Scope) (t : Ty) (x : Candidate) : Prop where
  | unnamed : First (Anonymous s t) s.recent x → Chooses s t x
  | named : (∀ y ∈ s.recent, ¬ Anonymous s t y) →
      First (Fits s t) s.recent x → Chooses s t x

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem chosen (s : Scope) (t : Ty) (x : Candidate) :
    choose s t = some x ↔ Chooses s t x := by
  have none : s.recent.find? (unnamedTest s t) = none ↔ ∀ y ∈ s.recent, ¬ Anonymous s t y := by
    simp only [List.find?_eq_none,← unnamed]
  constructor
  · unfold choose
    cases h : s.recent.find? (unnamedTest s t) with
    | none => exact fun e => .named (none.mp h) ((first (exact_type s t) ..).mp e)
    | some y => rintro e; cases e; exact .unnamed ((first (unnamed s t) ..).mp h)
  · intro h
    unfold choose
    cases h with
    | unnamed yes => rw [(first (unnamed s t) ..).mpr yes]
    | named no yes => rw [none.mpr no]; exact (first (exact_type s t) ..).mpr yes

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem taken (ok : Chooses s t x) : x ∈ s.recent ∧ x.type = t ∧ s.eligible x = true := by
  cases ok with
  | unnamed h => exact ⟨(occurrence h).1,(occurrence h).2.2⟩
  | named _ h => exact occurrence h

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem unavailable (s : Scope) (t : Ty) :
    choose s t = none ↔ ∀ y ∈ s.recent, ¬ Fits s t y := by
  unfold choose
  cases h : s.recent.find? (unnamedTest s t) with
  | none => simp only [List.find?_eq_none,← exact_type]
  | some y =>
    obtain ⟨m,_,yes⟩ := occurrence ((first (unnamed s t) ..).mp h)
    exact iff_of_false (by intro e; cases e) (fun no => no y m yes)

-- spec: perm.find fn.contract.find fn.contract.find.choice
def search (s : Scope) (t : Ty) : Except Unit Candidate :=
  match choose s t with
  | none => .error ()
  | some x => .ok x

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem selected (s : Scope) (t : Ty) (x : Candidate) :
    search s t = .ok x ↔ Chooses s t x := by
  rw [← chosen,search]
  cases choose s t <;> simp

-- spec: perm.find fn.contract.find fn.contract.find.choice
theorem rejected (s : Scope) (t : Ty) (e : Unit) :
    search s t = .error e ↔ ∀ y ∈ s.recent, ¬ Fits s t y := by
  rw [← unavailable,search]; cases e; cases choose s t <;> simp

-- spec: perm.find fn.contract.find fn.contract.find.choice
def stage (s : Scope) : Stage Ty Candidate Unit :=
  ⟨Chooses s,fun t _ => ∀ y ∈ s.recent, ¬ Fits s t y,search s,selected s,rejected s⟩

-- spec: perm.find fn.contract.find fn.contract.find.choice perm.lookup.normalize
def pipeline (d : Definitions) (s : Scope) : Stage Request Candidate (Sum Unit Unit) :=
  lookup d (stage s)

-- spec: perm.find fn.contract.find fn.contract.find.choice perm.lookup.normalize
theorem found (d : Definitions) (s : Scope) (q : Request) (x : Candidate) :
    (pipeline d s).check q = .ok x ↔ Chooses s (resolve d q) x := by
  rw [pipeline,searched]
  simp only [← resolved]
  exact ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩

-- spec: perm.find fn.contract.find fn.contract.find.choice perm.lookup.normalize
theorem needed (d : Definitions) (s : Scope) (q : Request) :
    (∃ x, (pipeline d s).check q = .ok x) ↔
      ∃ x ∈ s.recent, x.type = resolve d q ∧ s.eligible x = true := by
  simp only [found]
  constructor
  · exact fun ⟨x,h⟩ => ⟨x,taken h⟩
  · rintro ⟨x,m,h⟩
    cases p : choose s (resolve d q) with
    | none => exact False.elim (((unavailable ..).mp p) _ m h)
    | some y => exact ⟨_,(chosen ..).mp p⟩

end Reference.Validity.PermissionChoice
