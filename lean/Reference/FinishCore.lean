import Reference.Shared

/-! Chapter 13 derivations for the slice, independent of the source rules. -/
namespace Reference.Shared.Finish
open Proverb.CoreSpec
open Proverb.CoreSpec.Examples (LTy ArgsOk.mutElem)

set_option maxHeartbeats 1500000

def sig : Sig := signature 4
  [{ name := "hi", ty := .prop "i < 4" }, { name := "hj", ty := .prop "j < 4" },
   { name := "hd", ty := .prop "i != j" }]

def start : Flow :=
  { locals := [("c", { ty := .bool, content := .whole "c" }),
               ("r", { ty := readerTy, content := .whole "r" }),
               ("xs", { ty := arrayTy 4, access := .lent true, content := .whole "xs" }),
               ("i", { ty := word, content := .whole "i" }),
               ("j", { ty := word, content := .whole "j" })]
    logic := sig.params.map (fun p => (p.1, logic.snap p.2.2)) ++ sig.needs.map (fun q => (q.name, q.ty)) }

def joined := start.setContent "r" .moved

local macro "freshName" : tactic => `(tactic| (unfold State.fresh; decide))
local macro "noHold" : tactic => `(tactic| exact fun _ h => False.elim (List.not_mem_nil h))

private theorem wholeClosed (x : String) : (Content.whole x : Content String LTy).hasAnyOpen = false := by
  simp [Content.hasAnyOpen]

private theorem movedClosed : (Content.moved : Content String LTy).hasAnyOpen = false := by
  simp [Content.hasAnyOpen]

-- spec: core.check.call core.check.apart core.check.element core.check.return
theorem swapChecks :
    Checks logic decls sig [] joined (exchange "xs" "i" "j" "hi" "hj" "hd") := by
  unfold exchange invoke
  apply Checks.var
  · freshName
  · rfl
  apply Checks.assign
  · exact PlaceOk.loc rfl
  · exact ⟨by noHold, rfl, trivial⟩
  · rfl
  · apply RValOk.call (r := "$result")
    · apply Passes.intro
      · rfl
      · exact ⟨True.intro, rfl, rfl, rfl, IndicesOk.nil, by simp [swapSig]⟩
      · exact ⟨by noHold, by noHold⟩
      · noHold
      · intro h; cases h
      · apply ArgsOk.mutElem (v := "a'")
        · apply PlaceOk.elem (PlaceOk.loc rfl) rfl
          · exact OperandOk.copy (PlaceOk.loc rfl) trivial rfl (by noHold)
          · rfl
        · exact ⟨by noHold, rfl, rfl⟩
        · rfl
        · freshName
        apply ArgsOk.mutElem (v := "b'")
        · apply PlaceOk.elem (PlaceOk.loc rfl) rfl
          · exact OperandOk.copy (PlaceOk.loc rfl) trivial rfl (by noHold)
          · rfl
        · exact ⟨by noHold, rfl, rfl⟩
        · rfl
        · freshName
        exact ArgsOk.nil
      · exact LArgsOk.nil
      · exact ApartAll.cons
          (ApartFrom.proved (P := .prop "i != j") (by simp)
            (PlaceSep.paths rfl (PathSep.elems (by decide))) (by rfl) ApartFrom.nil)
          (ApartAll.cons ApartFrom.nil ApartAll.nil)
    · rfl
    · rfl
    · rfl
    · exact WritesAll.cons ⟨"xs", _, _, rfl, rfl, Replace.part (Through.elem (t := "xs") rfl .nil), rfl⟩
        (WritesAll.cons ⟨"xs", _, _, rfl, rfl, Replace.part (Through.elem (t := "xs") rfl .nil), rfl⟩
          WritesAll.nil)
    · exact GivesOk.nil
    · freshName
    · apply GivesOk.cons
      · freshName
      apply GivesOk.cons
      · freshName
      exact GivesOk.nil
  · rfl
  · exact ⟨"tmp", _, _, rfl, rfl, Replace.here, rfl⟩
  apply Checks.endE
  · rfl
  · rfl
  · exact Discardable.plain (Or.inl rfl)
  · noHold
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · noHold
  · exact OperandOk.const ConstOk.unit
  · rfl
  · exact ListedWhole.cons (PlaceOk.loc rfl) trivial ListedWhole.nil
  · intro e he
    change e ∈ [_, _, _, _, _] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> intro h
    · exact Discardable.plain (Or.inr trivial)
    · exact Discardable.moved
    · cases h
    all_goals exact Discardable.plain (Or.inr trivial)
  · intro e he
    change e ∈ [_, _, _, _, _] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      first | exact movedClosed | exact wholeClosed _
  · intro h; cases h
  · rfl
  · exact JumpArgsOk.nil
  · noHold

-- spec: core.check.join
theorem enters : Enters logic decls start [] [] ["r"] ["r"] [] joined :=
  ⟨[], [], start, by decide, by noHold, .nil, .nil,
   fun _ h => ⟨Or.inr h, List.not_mem_nil⟩, by noHold, .nil, rfl⟩

def destination : JoinSig String LTy :=
  { listed := [], params := [], base := start, unavailable := ["r"], moved := ["r"] }

-- spec: core.check.move core.check.call core.check.assign core.check.end
-- Both a call consuming the argument and a call of its drop glue move it.
local macro "moveReader" : tactic => `(tactic| (
  unfold consume invoke
  apply Checks.var
  · freshName
  · rfl
  apply Checks.assign
  · exact PlaceOk.loc rfl
  · exact ⟨by noHold, rfl, trivial⟩
  · rfl
  · apply RValOk.call (r := "$result")
    · apply Passes.intro
      · rfl
      · exact ⟨True.intro, rfl, rfl, rfl, IndicesOk.nil, by simp [takesReader]⟩
      · exact ⟨by noHold, by noHold⟩
      · noHold
      · intro h; cases h
      · apply ArgsOk.val
        · exact OperandOk.move (PlaceOk.loc rfl) (fun h => h) rfl rfl
            ⟨by noHold, rfl, trivial⟩ ⟨"r", _, _, rfl, rfl, Replace.here, rfl⟩
        · exact OperandUses.move (PlaceOk.loc rfl)
        · rfl
        · exact ArgsOk.nil
      · exact LArgsOk.nil
      · exact ApartAll.cons ApartFrom.nil ApartAll.nil
    · rfl
    · rfl
    · rfl
    · exact WritesAll.nil
    · exact GivesOk.nil
    · freshName
    · exact GivesOk.nil
  · rfl
  · exact ⟨"tmp", _, _, rfl, rfl, Replace.here, rfl⟩
  apply Checks.endE
  · rfl
  · rfl
  · exact Discardable.plain (Or.inl rfl)
  · noHold))

-- spec: core.check.join core.check.case
def finishBody : Body :=
  .join "J" [] [] (exchange "xs" "i" "j" "hi" "hj" "hd")
    (branch "c" (consume "consume" "r" (.jump "J" []))
                (consume "drop<Reader>" "r" (.jump "J" [])))

theorem finishChecks : FnChecks logic decls sig finishBody := by
  refine ⟨(fun h => nomatch h), ?_⟩
  apply Checks.join enters swapChecks
  apply Checks.case
  · exact OperandOk.copy (PlaceOk.loc rfl) trivial rfl (by noHold)
  · rfl
  · rfl
  · freshName
  · intro a ha
    simp at ha
    rcases ha with rfl | rfl <;> simp
  · intro a ha Us h
    simp at ha
    rcases ha with rfl | rfl <;> simp [List.lookup] at h <;> subst Us <;> simp [payloadNames]
  intro a ha Us h
  simp at ha
  rcases ha with rfl | rfl <;> simp [List.lookup] at h <;> subst Us
  all_goals
    moveReader
    apply Checks.jump (js := destination) rfl
    refine ⟨_, ListedWhole.nil, JumpArgsOk.nil, by noHold, rfl, ?_, by noHold, rfl⟩
    intro x hx
    have e : x = "r" := List.mem_singleton.mp hx
    subst x
    exact ⟨_, rfl, rfl⟩

-- spec: values.drop core.check.return
theorem consumeChecks :
    FnChecks logic decls takesReader (consume "drop<Reader>" "r" (.ret (.const .unit) [])) := by
  refine ⟨(fun h => nomatch h), ?_⟩
  moveReader
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · noHold
  · exact OperandOk.const ConstOk.unit
  · rfl
  · exact ListedWhole.nil
  · intro e he
    change e ∈ [_] at he
    rw [List.mem_singleton] at he
    subst e
    exact fun _ => Discardable.moved
  · intro e he
    change e ∈ [_] at he
    rw [List.mem_singleton] at he
    subst e
    exact movedClosed
  · intro h; cases h
  · rfl
  · exact JumpArgsOk.nil
  · noHold

-- spec: core.check.copy values.open.join
-- The invalid field read has no Core copy derivation at the join either.
theorem noReadAfterJoin {T t s} :
    ¬ OperandOk logic decls joined (.copy (.field (.loc "r") "n")) T t s := by
  intro h
  obtain ⟨_, _, hp, _⟩ := h.copy_inv
  obtain ⟨_, _, _, root, _, shape⟩ := hp.field_inv
  obtain ⟨_, _, hl⟩ := root.loc_inv
  change some {ty := readerTy, content := .moved : Local String LTy} = _ at hl
  have hc := congrArg Local.content (Option.some.inj hl)
  rcases shape with ⟨_, _, ho, _⟩ | ⟨_, _, _, hw, _⟩
  · cases hc.trans ho
  · cases hc.trans hw

-- spec: core.check.drop-def core.check.return
def dropSig : Sig := { params := [("self", .mut, readerTy)], dropDef := true }

theorem dropChecks : FnChecks logic decls dropSig (.ret (.const .unit) []) := by
  refine ⟨(fun h => nomatch h), ?_⟩
  apply Checks.ret
  · rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · noHold
  · exact OperandOk.const ConstOk.unit
  · rfl
  · exact ListedWhole.nil
  · intro e he
    change e ∈ [_] at he
    rw [List.mem_singleton] at he
    subst e
    intro h
    cases h
  · intro e he
    change e ∈ [_] at he
    rw [List.mem_singleton] at he
    subst e
    exact wholeClosed _
  · exact fun _ => ⟨_, _, _, _, rfl, rfl, Or.inl ⟨_, rfl⟩⟩
  · rfl
  · exact JumpArgsOk.nil
  · noHold

end Reference.Shared.Finish
