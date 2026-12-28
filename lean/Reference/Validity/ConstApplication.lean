import Reference.Validity.ConstPattern
import Reference.Validity.Resolution

/-! A const equality is an obligation of applying the selected row.
Changing the values at use sites can make this obligation fail while the
ordered list of implementation or member identities stays the same. -/
namespace Reference.Validity.ConstApplication
open ConstDispatch ConstPattern

variable {V : Nat → Type} {ids : List Nat}

/-- The first occurrence supplies the proposed value. Earlier bindings
outside a selected head are irrelevant to this local substitution. -/
-- spec: gen.impl.const
def assignment : {is : List Nat} → Values V is → (i : Nat) → Option (V i)
  | _, .nil, _ => none
  | _, .cons (id := d) v rest, i => if h : d = i then h ▸ some v else assignment rest i

/-- Any satisfying substitution agrees at every occurrence with the first
value at that binder. No equality decision on value types is used here. -/
-- spec: gen.impl.const
theorem forced (vs : Values V ids) (env : (i : Nat) → Option (V i)) (h : Matches env vs)
    (i : Nat) (occurs : i ∈ ids) : assignment vs i = env i := by
  induction vs with
  | nil => simp at occurs
  | @cons d ds v rest ih =>
    by_cases same : d = i
    · subst i; simpa [assignment] using h.1.symm
    · have inside : i ∈ ds := (List.mem_cons.mp occurs).resolve_left (Ne.symm same)
      simpa [assignment, same] using ih h.2 inside

variable [∀ i, DecidableEq (V i)]

-- spec: gen.impl.const
def agrees (env : (i : Nat) → Option (V i)) : {is : List Nat} → Values V is → Bool
  | _, .nil => true
  | _, .cons (id := d) v rest => decide (env d = some v) && agrees env rest

-- spec: gen.impl.const
theorem agrees_iff (env : (i : Nat) → Option (V i)) (vs : Values V ids) :
    agrees env vs = true ↔ Matches env vs := by
  induction vs <;> simp_all [agrees, Matches]

/-- Existential matching is decidable by using the first value and checking
all occurrences against it, including non-adjacent and interleaved ones. -/
-- spec: gen.impl.const
theorem consistent (vs : Values V ids) :
    agrees (assignment vs) vs = true ↔ ∃ env, Matches env vs := by
  rw [agrees_iff]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨env, good⟩
    exact (matches_congr vs _ _ (forced vs env good)).mpr good

-- spec: gen.impl.const
theorem distinct (vs : Values V ids) (fresh : ids.Nodup) :
    agrees (assignment vs) vs = true := by
  obtain ⟨env, good, _⟩ := instantiate vs fresh (fun _ => none)
  exact (consistent vs).mpr ⟨_,good⟩

-- spec: gen.impl.const
theorem twice (i : Nat) (a b : V i) :
    let vs : Values V [i,i] := .cons a (.cons b .nil)
    agrees (assignment vs) vs = true ↔ a = b := by
  exact (consistent _).trans (repeated i a b)

-- spec: gen.impl.const
inductive Fault where
  | missing | ambiguous | disagreement
  deriving DecidableEq

variable {D : Type} {binders : D → List Nat}

/-- Input rows already matched the ordinary type pattern. Inspect values
only after selection has produced a unique row. -/
-- spec: gen.impl.const
def applyRow (args : (d : D) → Values V (binders d)) : List D → Except Fault D
  | [] => .error .missing
  | [d] => if agrees (assignment (args d)) (args d) then .ok d else .error .disagreement
  | _ :: _ :: _ => .error .ambiguous

-- spec: gen.impl.const
def Failure (args : (d : D) → Values V (binders d)) (rows : List D) : Fault → Prop
  | .missing => rows = []
  | .ambiguous => 2 ≤ rows.length
  | .disagreement => ∃ d, rows = [d] ∧ ¬ ∃ env, Matches env (args d)

-- spec: gen.impl.const
theorem applies (args : (d : D) → Values V (binders d)) (rows : List D) (d : D) :
    applyRow args rows = .ok d ↔ rows = [d] ∧ ∃ env, Matches env (args d) := by
  match rows with
  | [] | _ :: _ :: _ => simp [applyRow]
  | [x] =>
    by_cases same : x = d
    · subst x; simp [applyRow, ← consistent]
    · cases h : agrees (assignment (args x)) (args x) <;> simp [applyRow, same, h]

-- spec: gen.impl.const
theorem failures (args : (d : D) → Values V (binders d)) (rows : List D) (e : Fault) :
    applyRow args rows = .error e ↔ Failure args rows e := by
  match rows with
  | [] | _ :: _ :: _ => cases e <;> simp [applyRow, Failure]
  | [x] =>
    cases h : agrees (assignment (args x)) (args x) <;>
      cases e <;> simp [applyRow, Failure, ← consistent, h]

-- spec: gen.impl.const
def stage (args : (d : D) → Values V (binders d)) : Stage (List D) D Fault where
  valid rows d := rows = [d] ∧ ∃ env, Matches env (args d)
  rejects := Failure args
  check := applyRow args
  accepts := applies args
  errors := failures args

/-- For arbitrary registries and arbitrary changes to const and logical
arguments, any two successful applications return the identical row.
A disagreement rejects the use even when some other row could bind its values. -/
-- spec: gen.impl.const
theorem same_row (head : D → Slots) (ds : List D) {q q' : Slots} (change : Varies q q')
    (a b : (d : D) → Values V (binders d)) (x y : D)
    (first : applyRow a (candidates head ds q) = .ok x)
    (second : applyRow b (candidates head ds q') = .ok y) : x = y := by
  have one := ((applies ..).mp first).1
  have two := ((applies ..).mp second).1
  exact (List.cons.inj (one.symm.trans ((unchanged head ds change).trans two))).1

open Reference.Organization

/-- Even if a trait member alone would succeed, a single accessible
inherent method has priority. If its substitution fails the use fails.
The other candidates and their order are arbitrary. -/
-- spec: gen.impl.const mod.method.clash
theorem no_retry (scope bounds : List String) (ms : List MethodCandidate)
    {slots : MethodCandidate → List Nat} (args : (m : MethodCandidate) → Values V (slots m))
    (own : MethodCandidate) (present : own ∈ ms)
    (accessible : own.accessible = true) (inherent : own.traitId = none)
    (unique : ∀ m ∈ ms, m.accessible = true → m.traitId = none → m = own)
    (disagree : ¬ ∃ env, Matches env (args own)) :
    applyRow args (selectMethods scope bounds ms) = .error .disagreement := by
  have belongs (m : MethodCandidate) : m ∈ selectMethods scope bounds ms ↔ m = own := by
    rw [Resolution.methods]
    constructor
    · rintro ⟨member, avail, h | h⟩
      · exact unique m member avail.1 h
      · exact (h ⟨own,present,accessible,inherent⟩).elim
    · rintro rfl
      exact ⟨present, ⟨accessible, by simp [inherent]⟩, Or.inl inherent⟩
  have singleton (xs : List MethodCandidate)
      (all : ∀ m, m ∈ xs.eraseDups ↔ m = own) : xs.eraseDups = [own] := by
    simp only [List.mem_eraseDups] at all
    cases xs with
    | nil => cases (all own).mpr rfl
    | cons m ms =>
      have first := (all m).mp (by simp)
      subst m
      rw [List.eraseDups_cons]
      have rest : ms.filter (fun b => !b == own) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b h
        simp [(all b).mp (by simp [h])]
      rw [rest, List.eraseDups_nil]
  apply (failures ..).mpr
  refine ⟨own, ?_, disagree⟩
  simp only [selectMethods] at belongs ⊢
  split at belongs <;> rename_i h <;> simp only [h, ↓reduceIte] <;> exact singleton _ belongs

end Reference.Validity.ConstApplication
