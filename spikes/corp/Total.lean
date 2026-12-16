import Examples
namespace Examples
open Native

/-- A schedule-independent step count for straight-line code. Fault has
    arbitrary residual work. Correctness rules it out separately. -/
inductive Work : Code → Nat → Prop where
  | done (v) : Work (.done v) 0
  | fault (n) : Work .fault n
  | call {op k n} : (∀ v, Work (k v) n) → Work (.call op k) (n+1)
  | fork {l r k a b n} : Work l a → Work r b → (∀ x y, Work (k x y) n) →
      Work (.fork l r k) (a+b+n+1)

theorem countsDown {s t : MachineState} {n : Nat} (step : Step s t)
    (budget : Work s.threads n) : ∃ j, n = j+1 ∧ Work t.threads j := by
  induction step generalizing n with
  | instr m op k =>
    cases budget with
    | call cont =>
      refine ⟨_,rfl,?_⟩
      unfold resume
      split
      · exact cont _
      · exact .fault _
  | left _ ih =>
    cases budget with
    | fork l r k =>
      obtain ⟨j,eq,h⟩ := ih l
      exact ⟨_,by omega,.fork h r k⟩
  | right _ ih =>
    cases budget with
    | fork l r k =>
      obtain ⟨j,eq,h⟩ := ih r
      exact ⟨_,by omega,.fork l h k⟩
  | join _ _ _ _ =>
    cases budget with
    | fork l r k =>
      cases l; cases r
      exact ⟨_,by omega,k _ _⟩

/-- All scheduling choices finish after exactly n steps. The step case
    requires at least one real successor so deadlock cannot imply success. -/
inductive Finishes (answer : Word) : Nat → MachineState → Prop where
  | stop {m : Memory} : (∀ p, m.get p = none) → Finishes answer 0 ⟨m,.done answer⟩
  | more {n s} : (∃ t, Step s t) → (∀ t, Step s t → Finishes answer n t) →
      Finishes answer (n+1) s

theorem finishes {c : Code} {answer : Word} (ok : Correct c answer)
    {n : Nat} {s : MachineState} (path : Steps ⟨initial,c⟩ s)
    (h : Work s.threads n) : Finishes answer n s := by
  induction n generalizing s with
  | zero =>
    rcases (ok s path).2.2 with ⟨e,clear⟩ | ⟨t,step⟩
    · cases s with
      | mk m th => change th = _ at e; subst th; exact .stop clear
    · obtain ⟨_,eq,_⟩ := countsDown step h
      contradiction
  | succ n ih =>
    rcases (ok s path).2.2 with ⟨e,_⟩ | next
    · rw [e] at h
      cases h
    · refine .more next ?_
      intro t step
      have extend {u v : MachineState} (prior : Steps u v) (last : Step v t) : Steps u t := by
        induction prior with
        | refl => exact .next last (.refl _)
        | next a _ ind => exact .next a (ind last)
      obtain ⟨_,eq,left⟩ := countsDown step h
      cases eq
      exact ih (extend path step) left

theorem readersFinish (v : Word) : Finishes (v+v) 8 ⟨initial,readers v⟩ := by
  apply finishes (readersSafe v) (.refl _)
  exact .call fun _ => .call fun _ =>
    .fork (.call fun _ => .done _) (.call fun _ => .done _)
      (fun _ _ => .call fun _ => .call fun _ => .call fun _ => .done _)

theorem incrementsFinish (a b : Word) : Finishes (a+b) 7 ⟨initial,increments a b⟩ := by
  apply finishes (incrementsSafe a b) (.refl _)
  exact .call fun _ => .call fun _ =>
    .fork (.call fun _ => .done _) (.call fun _ => .done _)
      (fun _ _ => .call fun _ => .call fun _ => .done _)
end Examples
