import Reference.Validity.TailCompare

/-! The first reaching arm determines the interleaving at the let.
Each predecessor supplies the same two ordered columns, though its
original interleaving and the identities of its arguments can differ. -/
namespace Reference.Validity.TailJoin
open TailEntry TailCompare TailBlock

-- spec: fn.contract.tail.branches
def route (take : Kind → Bool) (xs : List Entry) : List Row :=
  xs.map fun e => (e,if take e.key.1 then .pass else .stay)

-- spec: fn.contract.tail.branches
def pass (take : Kind → Bool) (xs : List Entry) := exports (route take xs)

-- spec: fn.contract.tail.branches
theorem filtered (take : Kind → Bool) (xs : List Entry) :
    pass take xs = xs.filter (fun e => take e.key.1) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold pass route exports at *
    cases h : take e.key.1 <;> simp only [List.map_cons,List.filterMap_cons,List.filter_cons,
      h,Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,ih]

-- spec: fn.contract.tail.branches
theorem ordered (take : Kind → Bool) (xs : List Entry) (k : Kind) :
    column k (pass take xs) = if take k then column k xs else [] := by
  rw [filtered]
  induction xs with
  | nil => cases take k <;> rfl
  | cons x xs ih =>
    by_cases h : x.key.1 = k
    · unfold column select at *
      cases pick : take k <;> simp [h,pick,-List.filter_filter,-List.filter_eq_nil_iff] at ih ⊢ <;> exact ih
    · unfold column select at *
      cases pick : take x.key.1 <;> simp [h,pick,-List.filter_filter,-List.filter_eq_nil_iff] <;> exact ih

-- spec: fn.contract.tail.branches
structure Plan where
  output : List Entry
  arms : List (List Row)

-- spec: fn.contract.tail.branches
def build (outer : Nat) (a : Arm) (xs : List Arm) (take : Kind → Bool) : Plan :=
  ⟨pass take (layout outer a),(a::xs).map fun b => route take (layout outer b)⟩

-- spec: fn.contract.tail.branches
def merge (outer : Nat) (xs : List Arm) : Option Plan :=
  match live xs with
  | [] => none
  | a::bs => some (build outer a bs (agree outer a bs))

-- spec: fn.contract.tail.branches
inductive Routed (outer : Nat) (a : Arm) (bs : List Arm) : Entry → Row → Prop where
  | yes : Agree outer a bs e.key.1 → Routed outer a bs e (e,.pass)
  | no : ¬Agree outer a bs e.key.1 → Routed outer a bs e (e,.stay)

-- spec: fn.contract.tail.branches
theorem routed (outer : Nat) (a : Arm) (bs : List Arm) (es : List Entry) (rs : List Row) :
    route (agree outer a bs) es = rs ↔ Each (Routed outer a bs) es rs := by
  constructor
  · rintro rfl
    induction es with
    | nil => exact .nil
    | cons e es ih =>
      apply Each.cons _ ih
      dsimp only
      split
      · exact .yes ((same ..).mp ‹_›)
      · next bad => exact .no (fun h => bad ((same ..).mpr h))
  · intro h
    induction h with
    | nil => rfl
    | cons step _ ih =>
      change (_,_) :: route _ _ = _
      rw [ih]
      cases step with
      | yes h => rw [ite_eq_left ((same ..).mpr h)]
      | no h => rw [ite_eq_right (fun x => h ((same ..).mp x))]

-- spec: fn.contract.tail.branches
def Valid (outer : Nat) (xs : List Arm) (out : Option Plan) :=
  match live xs, out with
  | [],none => True
  | a::bs,some p => ∃ rs rest, p.arms = rs :: rest ∧ p.output = exports rs ∧
      Each (fun b rows => Each (Routed outer a bs) (layout outer b) rows) (a::bs) p.arms
  | _,_ => False

-- spec: fn.contract.tail.branches
theorem mapped (outer : Nat) (a : Arm) (bs xs : List Arm) (rows : List (List Row)) :
    xs.map (fun b => route (agree outer a bs) (layout outer b)) = rows ↔
      Each (fun b rs => Each (Routed outer a bs) (layout outer b) rs) xs rows := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons b _ ih => exact .cons ((routed ..).mp rfl) ih
  · intro h; induction h with
    | nil => rfl
    | cons step _ ih => rw [List.map_cons,(routed ..).mpr step,ih]

-- spec: fn.contract.tail.branches
theorem merged (outer : Nat) (xs : List Arm) (out : Option Plan) :
    merge outer xs = out ↔ Valid outer xs out := by
  unfold merge Valid
  cases live xs with
  | nil => cases out <;> simp
  | cons a bs =>
    cases out with
    | none => simp
    | some p =>
      constructor
      · intro eq; cases eq; exact ⟨_,_,rfl,rfl,(mapped ..).mp rfl⟩
      · rcases p with ⟨es,ys⟩
        rintro ⟨rs,rest,eq,h,m⟩
        have all := (mapped ..).mpr m
        change ys = _ at eq
        change es = _ at h
        change _ = ys at all
        subst ys es
        rw [List.map_cons,List.cons.injEq] at all
        rw [← all.1,← all.2]; rfl

-- spec: fn.contract.tail.branches
def stage (outer : Nat) : Stage (List Arm) (Option Plan) Unit :=
  Stage.ofDecision (fun xs => Except.ok (ε := Unit) (merge outer xs)) (Valid outer)
    (by intro xs out; rw [Except.ok.injEq,merged])

end Reference.Validity.TailJoin
