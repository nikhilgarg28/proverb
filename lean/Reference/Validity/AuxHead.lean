import Reference.Validity.AuxLookup

/-! A list head has separate call searches. Its selected loans for Holds survive the calls, so they must exclude every other component's arguments. The contexts account for ordinary place eligibility, including prior reservations. Place identities here name disjoint permission parts after projection. -/
namespace Reference.Validity.AuxHead
open AuxLookup BorrowSearch AuxSignature

-- spec: ops.using.needs elab.hold
def Separate (a b : Selection) :=
  ∀ x ∈ a.loans, ∀ y ∈ b.loans, x.place = y.place →
    x.need.entry ≠ 2 ∧ y.need.entry ≠ 2

-- spec: ops.using.needs elab.hold
def apart (a b : Selection) : Bool :=
  a.loans.all fun x => b.loans.all fun y =>
    decide (x.place = y.place → x.need.entry ≠ 2 ∧ y.need.entry ≠ 2)

-- spec: ops.using.needs elab.hold
theorem separated (a b : Selection) : apart a b = true ↔ Separate a b := by
  simp only [apart,List.all_eq_true,decide_eq_true_eq,Separate]

-- spec: ops.using.needs elab.hold
def fits : List Selection → Bool
  | [] => true
  | o :: os => os.all (apart o) && fits os

-- spec: ops.using.needs elab.hold
theorem pairwise (os : List Selection) : fits os = true ↔ os.Pairwise Separate := by
  induction os with
  | nil => simp [fits]
  | cons o os ih => simp [fits,ih,List.all_eq_true,separated]

-- spec: ops.using.needs elab.hold
def Valid (e : Env) (is : List Input) (os : List Selection) :=
  Each (Selected e) is os ∧ os.Pairwise Separate

-- spec: ops.using.needs elab.hold
def resolve (e : Env) (is : List Input) : Except Unit (List Selection) := do
  let os ← is.mapM (select e)
  if fits os then .ok os else .error ()

-- spec: ops.using.needs elab.hold
theorem resolved (e : Env) (is : List Input) (os : List Selection) :
    resolve e is = .ok os ↔ Valid e is os := by
  have walk (xs : List Selection) : is.mapM (select e) = .ok xs ↔ Each (Selected e) is xs :=
    traverse _ _ _ (fun i _ => selected e i) _
  simp only [resolve,bind_ok,walk,
    guard_success,pairwise,Except.ok.injEq,Valid]
  constructor
  · rintro ⟨_,ok,h,rfl⟩; exact ⟨ok,h⟩
  · exact fun h => ⟨_,h.1,h.2,rfl⟩

-- spec: ops.using.needs elab.hold
def stage (e : Env) := Stage.ofDecision (resolve e) (Valid e) (resolved e)

-- spec: ops.using.needs elab.hold
theorem ordered (h : Valid e is os) : os.map Selection.kind = is.map Input.kind := by
  have hs := h.1
  clear h
  induction hs with
  | nil => rfl
  | cons head _ ih => simp only [List.map_cons,head.1,ih]

-- spec: ops.using.needs elab.hold
theorem individual (h : Valid e is os) (m : o ∈ os) :
    ∃ i ∈ is, (AuxLookup.stage e).check i = .ok o := by
  have hs := h.1
  clear h
  induction hs with
  | nil => cases m
  | cons head _ ih =>
    rcases List.mem_cons.mp m with rfl | r
    · exact ⟨_,List.mem_cons_self,(Stage.accepts ..).mpr head⟩
    · obtain ⟨i,mem,ok⟩ := ih r
      exact ⟨i,List.mem_cons_of_mem _ mem,ok⟩

-- spec: ops.using.needs elab.hold
theorem two (e : Env) (a b : Input) (x y : Selection) :
    (stage e).check [a,b] = .ok [x,y] ↔
      (AuxLookup.stage e).check a = .ok x ∧ (AuxLookup.stage e).check b = .ok y ∧
      Separate x y := by
  rw [Stage.accepts,Stage.accepts,Stage.accepts]
  constructor
  · rintro ⟨h,s⟩
    cases h with
    | cons l tail =>
      cases tail with
      | cons r => exact ⟨l,r,(List.pairwise_cons.mp s).1 _ List.mem_cons_self⟩
  · rintro ⟨l,r,free⟩
    exact ⟨.cons l (.cons r .nil),by simp [free]⟩

end Reference.Validity.AuxHead
