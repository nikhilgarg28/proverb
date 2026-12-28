import Reference.Validity.DecidableMember

/-! Dependent products represent heterogeneous tuples. The comparison
works for every arity. The std entry is available only through arity 12. -/
namespace Reference.Validity.DecidableTuple
open DecidableMember

variable {n : Nat} {T : Fin n → Type}

-- spec: gen.std.decidable-eq logic.decide.known
def compare (fields : ∀ i, Entry (T i)) (x y : ∀ i, T i) : Bool :=
  (List.finRange n).all fun i => (fields i).same (x i) (y i)

-- spec: gen.std.decidable-eq logic.decide.known
theorem components (fields : ∀ i, Entry (T i)) (x y : ∀ i, T i) :
    compare fields x y = true ↔ ∀ i, x i = y i := by
  simp [compare,List.all_eq_true,fun i => (fields i).decides (x i) (y i)]

-- spec: gen.std.decidable-eq
def product (fields : ∀ i, Entry (T i)) : Entry (∀ i, T i) :=
  ⟨compare fields, fun x y => (components fields x y).trans
    ⟨fun h => funext h,fun h i => congrFun h i⟩⟩

-- spec: gen.std.decidable-eq
def provide (entries : ∀ i, Option (Entry (T i))) : Except Unit (Entry (∀ i, T i)) :=
  if h : n ≤ 12 ∧ ∀ i, (entries i).isSome = true then
    .ok (product fun i => (entries i).get (h.2 i))
  else .error ()

-- spec: gen.std.decidable-eq
theorem provided (entries : ∀ i, Option (Entry (T i))) (out : Entry (∀ i, T i)) :
    provide entries = .ok out ↔ n ≤ 12 ∧ ∀ i, entries i ≠ none := by
  simp only [provide,Option.isSome_iff_ne_none]
  split
  · rename_i yes
    exact iff_of_true (congrArg Except.ok (DecidableMember.unique _ out)) yes
  · rename_i no; exact iff_of_false (by simp) no

-- spec: gen.std.decidable-eq
theorem selected (entries : ∀ i, Option (Entry (T i))) (out : Entry (∀ i, T i)) :
    provide entries = .ok out ↔ n ≤ 12 ∧ ∃ fields, (∀ i, entries i = some (fields i)) ∧
      out = product fields := by
  constructor
  · intro h
    obtain ⟨size,all⟩ := (provided ..).mp h
    let fields := fun i => (entries i).get (Option.isSome_iff_ne_none.mpr (all i))
    exact ⟨size,fields,fun i => (Option.some_get _).symm,DecidableMember.unique _ _⟩
  · rintro ⟨size,fields,atField,_⟩
    exact (provided ..).mpr ⟨size,fun i => by rw [atField i]; simp⟩

-- spec: gen.std.decidable-eq
theorem rejected (entries : ∀ i, Option (Entry (T i))) :
    provide entries = .error () ↔ 12 < n ∨ ∃ i, entries i = none := by
  simp only [provide,Option.isSome_iff_ne_none]
  split
  · rename_i yes
    exact iff_of_false (by simp)
      (fun h => h.elim (Nat.not_lt.mpr yes.1) (fun ⟨i,e⟩ => yes.2 i e))
  · rename_i no
    refine iff_of_true rfl ?_
    by_cases size : n ≤ 12
    · right
      have missing : ¬ ∀ i, entries i ≠ none := fun all => no ⟨size,all⟩
      have noAll : ¬ ∀ i, (entries i).isSome = true := by simpa only [Option.isSome_iff_ne_none] using missing
      obtain ⟨i,h⟩ := Decidable.not_forall.mp noAll
      exact ⟨i,by cases eq : entries i <;> simp_all⟩
    · exact .inl (Nat.lt_of_not_ge size)

-- spec: gen.std.decidable-eq
def stage (T : Fin n → Type) :
    Stage (∀ i, Option (Entry (T i))) (Entry (∀ i, T i)) Unit where
  valid es out := n ≤ 12 ∧ ∃ fields, (∀ i, es i = some (fields i)) ∧ out = product fields
  rejects es _ := 12 < n ∨ ∃ i, es i = none
  check := provide
  accepts := selected
  errors es _ := rejected es

end Reference.Validity.DecidableTuple
