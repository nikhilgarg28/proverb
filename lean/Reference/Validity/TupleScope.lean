import Reference.Validity.TupleReads

/-! Check every read of each direct part against the surrounding
site and the prefix of sibling declarations. No expression or proof
is needed to reject an illegal type. -/
namespace Reference.Validity.TupleScope
open TupleReads SignatureRows SignatureRefs
open VersionRead (refs)

variable (e : Env)

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def Valid (pre xs : List Field) :=
  ∀ left x right, xs = left ++ x :: right →
    ∀ u ∈ refs x.type, Permitted e (pre ++ left) x.kind u

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def test (pre : List Field) : List Field → Bool
  | [] => true
  | x :: xs => (refs x.type).all (legal e pre x.kind) && test (pre ++ [x]) xs

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
theorem tested (pre xs : List Field) : test e pre xs = true ↔ Valid e pre xs := by
  induction xs generalizing pre with
  | nil =>
    refine iff_of_true rfl ?_
    intro left x right eq
    cases left <;> cases eq
  | cons x xs ih =>
    simp only [test,Bool.and_eq_true,List.all_eq_true,permitted,ih]
    constructor
    · rintro ⟨a,b⟩ left y right eq
      cases left with
      | nil =>
        cases eq; rw [List.append_nil]
        exact a
      | cons z zs =>
        cases (List.cons.inj eq).1
        have p := b zs y right (List.cons.inj eq).2
        rwa [List.append_assoc,List.singleton_append] at p
    · intro h
      refine ⟨?_,?_⟩
      · simpa only [List.append_nil] using h [] x xs rfl
      · intro left y right eq
        rw [List.append_assoc,List.singleton_append]
        exact h (x :: left) y right (congrArg (x :: ·) eq)

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def check (pre xs : List Field) : Except Unit (List Field) :=
  if test e pre xs then .ok xs else .error ()

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
theorem checked (pre xs ys : List Field) :
    check e pre xs = .ok ys ↔ Valid e pre xs ∧ xs = ys := by
  rw [check,guard_success,tested,Except.ok.injEq]

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def stage (pre : List Field) := Stage.ofDecision (check e pre)
  (fun xs ys => Valid e pre xs ∧ xs = ys) (checked e pre)

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
theorem invalid (pre xs : List Field) (p : xs = left ++ x :: right)
    (m : u ∈ refs x.type) (bad : ¬Permitted e (pre ++ left) x.kind u) :
    (stage e pre).check xs = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h,_⟩
  exact bad (h left x right p u m)

-- spec: types.tuple.dependent types.struct.dependent
theorem earlier_only {pre xs : List Field} (ok : Valid e pre xs)
    (p : xs = left ++ x :: right) (m : u ∈ refs x.type) (pos : u.root = .slot i) :
    i < (pre ++ left).length := by
  cases ok left x right p u m with
  | outer | returned => cases pos
  | earlier h => cases pos; exact h
  | released _ q _ =>
    cases pos
    obtain ⟨small,_⟩ := List.getElem?_eq_some_iff.mp q
    exact small

-- spec: types.tuple.dependent fn.contract.final
theorem mutation {pre xs : List Field} (ok : Valid e pre xs)
    (p : xs = left ++ x :: right) (m : u ∈ refs x.type) (pos : u.root = .outer n) :
    e.source n ≠ .mutableLocal ∧ (e.source n = .mutableParam → e.site ≠ .ordinary) := by
  cases ok left x right p u m with
  | earlier | released => cases pos
  | outer a b => cases pos; exact ⟨a,b⟩
  | returned a b =>
    cases pos
    refine ⟨by simp [b],fun _ => ?_⟩
    rcases a with h|⟨h,_⟩ <;> simp [h]

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
theorem part {pre xs : List Field} (ok : Valid e pre xs)
    (p : xs = left ++ x :: right) (m : u ∈ refs x.type) (last : u.final = true) :
    FinalSite e.site x.kind := by
  cases ok left x right p u m with
  | earlier | outer => cases last
  | returned a _ | released a _ _ => exact a

end Reference.Validity.TupleScope
