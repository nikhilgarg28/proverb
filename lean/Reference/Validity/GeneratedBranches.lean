import Reference.Validity.GeneratedGuards

/-! The three short-circuit recursion fixtures under the original
natural-number measure. In the `both` case, the first recursive call is checked
at n - 1 and the second at n / 2, in the nested right context. -/
namespace Reference.Validity.GeneratedBranches
open GeneratedGuards GeneratedCases GeneratedBody GeneratedRun DecisionInput
open DecisionAtom DecisionForm

-- spec: logic.decide.fn
def even : Nat → Prop
  | 0 => True
  | n + 1 => n + 1 = 2 ∨ ¬ even n

-- spec: logic.decide.fn
def claim : Example → Nat → Prop
  | .small | .both => fun n => n ≤ 9
  | .even => even

-- spec: logic.decide.fn
def test (r : DecisionScan.Resolve) (ctx : Scope) (n : Nat) :
    Term r ctx (.numeric 0 .nat .le []) (n ≤ 9) :=
  .transport (.numbers .nat n 9 .le []) ((UseCases.one ..).trans Int.ofNat_le)

-- spec: logic.decide.fn logic.fn.total
theorem half (n : Nat) : below 2 (n+1) ((n+1)/2) :=
  Nat.div_lt_self (Nat.zero_lt_succ _) (by decide)

-- spec: logic.decide.fn logic.facts.flow
def continuation (ex : Example) (n : Nat)
    (smaller : Earlier (right ex) below (fun _ => premises owner) (claim ex) (n+1)) :
    Term (context (right ex)) [.truth 4 false] (rightBody ex) (claim ex (n+1)) := by
  cases ex with
  | small =>
    refine .transport (.and (test _ _ (n+1)) (fun _ => n ≤ 9)
      (fun _ => recur smaller 1 _ (.tail _ (.tail _ (.head _))) n
        (Nat.lt_succ_self _) (admissible _))) ?_
    exact ⟨And.left,fun h => ⟨h,fun _ => Nat.le_trans (Nat.le_succ n) h⟩⟩
  | even =>
    refine .transport (.or (number _ _ 0 (n+1) 2) (fun _ => ¬ even n)
      (fun _ => .neg (recur smaller 1 _ (.tail _ (.tail _ (.head _))) n
        (Nat.lt_succ_self _) (admissible _)))) ?_
    change (_ ↔ n+1 = 2 ∨ ¬ even n)
    constructor
    · rintro (yes|rest)
      · exact .inl yes
      · by_cases h : n+1 = 2
        · exact .inl h
        · exact .inr (rest h)
    · exact fun h => h.imp_right fun no _ => no
  | both =>
    refine .transport (.and (recur smaller 1 _ (.tail _ (.head _)) n
      (Nat.lt_succ_self _) (admissible _))
      (fun _ => n+1 ≤ 9 ∧ ∀ _ : n+1 ≤ 9, (n+1)/2 ≤ 9)
      (fun _ => .and (test _ _ (n+1)) (fun _ => (n+1)/2 ≤ 9)
        (fun _ => recur smaller 2 _ (.tail _ (.tail _ (.tail _ (.head _))))
          ((n+1)/2) (half n) (admissible _)))) ?_
    refine ⟨fun h => (h.2 h.1).1,fun h => ⟨Nat.le_trans (Nat.le_succ n) h,?_⟩⟩
    exact fun _ => ⟨h,fun _ => Nat.le_trans (Nat.div_le_self _ _) h⟩

-- spec: logic.decide.fn logic.facts.flow
def exampleModel (ex : Example) : Model (right ex) below where
  facts _ := premises owner
  claim := claim ex
  body := claim ex
  opens _ _ := Iff.rfl
  operands
    | 0,_,_ =>
      .branch true (fun _ => claim ex 0)
        (fun _ => .transport (.bits true true .identity)
          ⟨fun _ => by cases ex <;> simp [claim,even],fun _ => rfl⟩)
        (fun h => nomatch h)
    | n+1,_,smaller =>
      .branch false (fun _ => claim ex (n+1)) (fun h => nomatch h)
        (fun _ => continuation ex n smaller)

-- spec: logic.decide.fn logic.facts.flow
theorem generated_all (ex : Example) :
    ∃ d, generate (exampleModel ex) (sourceMeasure (right ex)) = .ok (expected ex,d) ∧
      ∀ n a, d n a = true ↔ claim ex n := by
  have yes := branches ex
  have success : ∃ d, generate (exampleModel ex) (sourceMeasure (right ex)) = .ok (expected ex,d) := by
    unfold generate
    split
    · rename_i e bad; change GeneratedPlan.check counted (right ex) = _ at bad
      rw [yes] at bad; contradiction
    · rename_i p h
      obtain rfl := Except.ok.inj (h.symm.trans yes)
      exact ⟨_,rfl⟩
  obtain ⟨d,eq⟩ := success
  exact ⟨d,eq,((generated ..).mp eq).2⟩

-- spec: logic.decide.fn
theorem computes :
    ∃ d e, generate (exampleModel .small) (sourceMeasure (right .small)) = .ok (expected .small,d) ∧
      generate (exampleModel .even) (sourceMeasure (right .even)) = .ok (expected .even,e) ∧
      d 8 (admissible _) = true ∧ d 12 (admissible _) = false ∧ e 4 (admissible _) = true := by
  obtain ⟨d,s,small⟩ := generated_all .small
  obtain ⟨e,t,parity⟩ := generated_all .even
  refine ⟨d,e,s,t,(small ..).mpr (by decide : 8 ≤ 9),Bool.eq_false_iff.mpr ?_,(parity ..).mpr ?_⟩
  · exact fun h => (by decide : ¬ 12 ≤ 9) ((small ..).mp h)
  · simp [claim,even]

end Reference.Validity.GeneratedBranches
