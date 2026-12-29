import Reference.Validity.SignatureProgram

/-! Specialize scheduling to two sorts of jobs. A separate body
judgment consumes the already resolved inputs for its key. We do
not choose that judgment here. Regardless of its rules the ordering
gate applies to both sorts, and only signature jobs export entries. -/
namespace Reference.Validity.SignatureBatch
open ProofInputs SignatureProgram SignatureEntry SignatureJobs
open SignatureSchedule (Batch Table fire enabled ready meaning)
variable {A E : Type}

-- spec: logic.unfold.signature
def check (p : Program) (b : Stage Item A E) (i : Item) :
    Except (Sum Fault E) (Sum (List Entry) A) :=
  match i with
  | .signature k =>
    let h := p.header k
    ((SignatureFields.scan h.audience (frame h) h.fields).map Sum.inl).mapError Sum.inl
  | .logical _ | .runtime _ => ((b.check i).map Sum.inr).mapError Sum.inr

-- spec: logic.unfold.signature
def Valid (p : Program) (b : Stage Item A E) (i : Item) (v : Sum (List Entry) A) : Prop :=
  match i with
  | .signature k =>
    let h := p.header k
    ∃ ys, SignatureFields.Scoped h.audience (frame h) h.fields ys ∧ v = .inl ys
  | .logical _ | .runtime _ => ∃ y, b.valid i y ∧ v = .inr y

-- spec: logic.unfold.signature
def Rejects (p : Program) (b : Stage Item A E) (i : Item) (e : Sum Fault E) : Prop :=
  match i with
  | .signature k =>
    let h := p.header k
    ∃ bad, SignatureFields.Failed h.audience (frame h) h.fields bad ∧ e = .inl bad
  | .logical _ | .runtime _ => ∃ bad, b.rejects i bad ∧ e = .inr bad

-- spec: logic.unfold.signature
theorem accepted (p : Program) (b : Stage Item A E) (i : Item) (v : Sum (List Entry) A) :
    check p b i = .ok v ↔ Valid p b i v := by
  cases i <;> simp only [check,Valid,← SignatureFields.accepted,← b.accepts]
  · cases SignatureFields.scan _ _ _ <;> simp [Except.map,Except.mapError,eq_comm]
  all_goals cases b.check _ <;> simp [Except.map,Except.mapError,eq_comm]

-- spec: logic.unfold.signature
theorem rejected (p : Program) (b : Stage Item A E) (i : Item) (e : Sum Fault E) :
    check p b i = .error e ↔ Rejects p b i e := by
  cases i <;> simp only [check,Rejects,← SignatureFields.rejected,← b.errors]
  · cases SignatureFields.scan _ _ _ <;> simp [Except.map,Except.mapError,eq_comm]
  all_goals cases b.check _ <;> simp [Except.map,Except.mapError,eq_comm]

-- spec: logic.unfold.signature
def stage (p : Program) (b : Stage Item A E) : Stage Item (Sum (List Entry) A) (Sum Fault E) :=
  ⟨Valid p b,Rejects p b,check p b,accepted p b,rejected p b⟩

-- spec: logic.unfold.signature
def start (p : Program) : Batch (Sum (List Entry) A) := ⟨p.jobs,fun _ => none⟩

-- spec: logic.unfold.signature
def run (p : Program) (b : Stage Item A E) := runAt (stage p b) id

-- spec: logic.unfold.signature
theorem prerequisites (p : Program) (b : Stage Item A E) (s : Batch (Sum (List Entry) A))
    (i : Item) (step : fire (graph p) (run p b) i s ≠ .blocked) :
    (∀ loc k, .opens i loc k ∈ graph p → Item.logical k ∉ s.todo) ∧
    (∀ log j k, i = body log j → .read log j k ∈ graph p → Item.signature k ∉ s.todo) := by
  have h := ((ready ..).mp ((SignatureSchedule.fires ..).mp step)).2
  exact ⟨fun loc k mem => h _ mem rfl,fun log j k eq mem => h _ mem (by cases log <;> exact eq.symm)⟩

-- spec: logic.unfold.signature
theorem completes (p : Program) (b : Stage Item A E) (valid : plan p = .ok p) :
    ∃ t, Steps (Fires (fire (graph p) (run p b))) (.ok (start p)) t ∧
      (rules (graph p) ((SignatureProgram.accepted ..).mp valid).1 (run p b)).Final t
        (meaning (run p b) (start p)) :=
  finishes _ _ _ _

-- spec: logic.unfold.signature
theorem success (p : Program) (b : Stage Item A E) (valid : plan p = .ok p)
    (t : Batch (Sum (List Entry) A))
    (steps : Steps (Fires (fire (graph p) (run p b))) (.ok (start p)) (.ok t))
    (done : t.todo = []) (k : Nat) (mem : .signature k ∈ p.jobs) :
    let h := p.header k
    ∃ ys, t.saved (.signature k) = some (.inl ys) ∧
      SignatureFields.Scoped h.audience (frame h) h.fields ys := by
  have all := complete_table _ ((SignatureProgram.accepted ..).mp valid).1
    (stage p b) id _ _ steps done
  obtain ⟨_,eq,ys,ok,rfl⟩ := all.1 _ mem
  exact ⟨ys,eq,ok⟩

-- spec: logic.unfold.signature
theorem failure (p : Program) (b : Stage Item A E) (valid : plan p = .ok p)
    (k : Nat) (e : Fault)
    (steps : Steps (Fires (fire (graph p) (run p b))) (.ok (start p))
      (.error (.signature k,.inl e))) :
    let h := p.header k
    .signature k ∈ p.jobs ∧ SignatureFields.Failed h.audience (frame h) h.fields e := by
  obtain ⟨mem,_,bad,eq⟩ := justified _ ((SignatureProgram.accepted ..).mp valid).1
    (stage p b) id _ _ _ steps
  cases eq
  exact ⟨mem,bad⟩

end Reference.Validity.SignatureBatch
