import Reference.Validity.StrategyDemand

/-! The trace is in evaluation order. Only the four finishing
attempts change the goal reported on None. This includes attempts
inside a strategy whose final result discards their answers. -/
namespace Reference.Validity.StrategyReport
open StrategyGoal StrategyBody StrategyEvent StrategyTrace StrategyDemand
variable {P : Type}

-- spec: logic.strategy.run
def Quiet (es : List Event) := ∀ w k g, Event.builtin w (some (k,g)) ∉ es

-- spec: logic.strategy.run
def Last (due : Goal) (es : List Event) (shown : Goal) :=
  (Quiet es ∧ due = shown) ∨
  ∃ pre w k rest, es = pre ++ .builtin w (some (k,shown)) :: rest ∧ Quiet rest

-- spec: logic.strategy.run
theorem quiet (due : Goal) (es : List Event) (none : Quiet es) :
    es.foldl latest due = due := by
  induction es generalizing due with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih _ (fun w k g mem => none w k g (.tail _ mem))]
    cases e with
    | builtin w attempt =>
      rcases attempt with _|⟨k,g⟩
      · rfl
      · exact False.elim (none w k g (.head _))
    | _ => rfl

-- spec: logic.strategy.run
theorem rightmost (due : Goal) (es : List Event) (shown : Goal) :
    es.foldl latest due = shown ↔ Last due es shown := by
  constructor
  · induction es generalizing due with
    | nil => exact fun eq => .inl ⟨by simp [Quiet],eq⟩
    | cons e es ih =>
      rw [List.foldl_cons]
      intro eq
      rcases ih _ eq with ⟨no,same⟩|⟨pre,w,k,rest,rfl,no⟩
      · clear eq
        subst shown
        cases e with
        | builtin w a =>
          rcases a with _|⟨k,g⟩
          · exact .inl ⟨by simpa [Quiet] using no,rfl⟩
          · exact .inr ⟨[],w,k,es,rfl,no⟩
        | _ => exact .inl ⟨by simpa [Quiet] using no,rfl⟩
      · exact .inr ⟨e :: pre,w,k,rest,rfl,no⟩
  · rintro (⟨no,rfl⟩|⟨pre,w,k,rest,rfl,no⟩)
    · exact quiet _ _ no
    · rw [List.foldl_append,List.foldl_cons,quiet _ _ no]; rfl

-- spec: logic.strategy.run
inductive Problem where
  | interrupted (reason : Fault)
  | noProof (goal : Goal)

-- spec: logic.strategy.run logic.strategy.crate
structure Output (P : Type) where
  description : P
  context : Context

-- spec: logic.strategy.run logic.strategy.crate
def report (c : Compiler) (s : State) (p : Program P) : Except Problem (Output P) :=
  match run c s p with
  | .error f => .error (.interrupted f)
  | .ok ⟨out,none⟩ => .error (.noProof out.last)
  | .ok ⟨out,some proof⟩ => .ok ⟨proof,out.context⟩

-- spec: logic.strategy.run logic.strategy.crate
def Valid (c : Compiler) (s : State) (p : Program P) (out : Output P) :=
  ∃ u, Path c s (events p) u ∧ answer p = some out.description ∧ u.context = out.context

-- spec: logic.strategy.run logic.strategy.crate
def Rejects (c : Compiler) (s : State) (p : Program P) : Problem → Prop
  | .interrupted reason => Stops c s (events p) reason
  | .noProof g => (∃ u, Path c s (events p) u) ∧ answer p = none ∧ Last s.last (events p) g

-- spec: logic.strategy.run logic.strategy.crate
theorem reported (c : Compiler) (s : State) (p : Program P) (out : Output P) :
    report c s p = .ok out ↔ Valid c s p out := by
  cases out
  unfold report Valid
  constructor
  · split
    · intro bad; contradiction
    · intro bad; contradiction
    · intro h
      obtain ⟨path,eq⟩ := (ran ..).mp ‹_›
      cases Except.ok.inj h
      exact ⟨_,path,eq,rfl⟩
  · rintro ⟨u,path,eq,h⟩
    simp only [(ran c s p ⟨u,_⟩).mpr ⟨path,eq⟩,h]

-- spec: logic.strategy.run logic.strategy.crate
theorem rejected (c : Compiler) (s : State) (p : Program P) (err : Problem) :
    report c s p = .error err ↔ Rejects c s p err := by
  cases err with
  | interrupted reason =>
    rw [Rejects,← StrategyDemand.failed,report]
    cases run c s p with
    | error => simp
    | ok r => rcases r with ⟨_,_|_⟩ <;> simp
  | noProof shown =>
    rw [Rejects,← rightmost,report]
    constructor
    · split
      · intro bad; cases Except.error.inj bad
      · intro eq
        obtain ⟨path,no⟩ := (ran ..).mp ‹_›
        cases Except.error.inj eq
        exact ⟨⟨_,path⟩,no,(last _ _ _ _ path).symm⟩
      · intro bad; contradiction
    · rintro ⟨⟨u,path⟩,no,eq⟩
      simp only [(ran c s p ⟨u,none⟩).mpr ⟨path,no⟩,last _ _ _ _ path,eq]

-- spec: logic.strategy.run logic.strategy.crate
def stage (P : Type) (c : Compiler) (s : State) : Stage (Program P) (Output P) Problem :=
  ⟨Valid c s,Rejects c s,report c s,reported c s,rejected c s⟩

end Reference.Validity.StrategyReport
