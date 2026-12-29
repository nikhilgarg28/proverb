import Reference.Validity.LoanCore
import Reference.Validity.LoanErase

/-! Read the two streams back in source order at the resolved
type. This recovers the precise positions of the operands. Replaying
a checked Core group with its explicit terms preserves both the
value and the exact group, including every nested proof list. -/
namespace Reference.Validity.LoanReplay
open LoanShape LoanSource LoanRead LoanCheck

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def merge : Rows → Group (Option Nat) → Except Unit Source
  | .nil,⟨.nil,[]⟩ => .ok .nil
  | .place _ _ xs,⟨.one i ps,ts⟩ | .nested _ _ xs,⟨.one i ps,ts⟩ =>
      Source.place .read i <$> merge xs ⟨ps,ts⟩
  | .proof _ xs,⟨ps,a :: ts⟩ => Source.term a <$> merge xs ⟨ps,ts⟩
  | .nested _ ys xs,⟨.node qs us ps,ts⟩ =>
      if 0 < places ys then do
        let q ← merge ys ⟨qs,us⟩
        return .nested q (← merge xs ⟨ps,ts⟩)
      else .error ()
  | _,_ => .error ()

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem merged (xs : Rows) (g : Group (Option Nat)) (s : Source) :
    merge xs g = .ok s ↔ Lowers .read xs s g := by
  constructor
  · induction xs generalizing g s with
    | nil => rcases g with ⟨_|_|_,_|_⟩ <;> intro h <;> cases h; exact .nil
    | logical => intro h; cases h
    | place k t xs ih =>
      rcases g with ⟨_|_|_,_⟩ <;> try intro h; cases h; done
      rw [merge,map_ok]
      rintro ⟨_,h,rfl⟩; exact .place (ih _ _ h)
    | proof t xs ih =>
      rcases g with ⟨_,_|_⟩ <;> try intro h; cases h; done
      rw [merge,map_ok]
      rintro ⟨_,h,rfl⟩; exact .term rfl (ih _ _ h)
    | nested t ys xs l ih =>
      rcases g with ⟨_|_|_,_⟩
      · intro h; cases h
      · rw [merge,map_ok]
        rintro ⟨_,h,rfl⟩; exact .whole (ih _ _ h)
      · simp only [merge,guard_success,bind_ok,pure,Except.pure,Except.ok.injEq]
        rintro ⟨a,_,p,_,q,rfl⟩; exact .nested a (l _ _ p) (ih _ _ q)
  · intro h
    induction h with
    | nil => rfl
    | place _ ih | whole _ ih => rw [one,merge,map_ok]; exact ⟨_,ih,rfl⟩
    | term _ _ ih => rw [attach,merge,map_ok]; exact ⟨_,ih,rfl⟩
    | nested a _ _ l r =>
      simp only [nest,merge,guard_success,bind_ok,pure,Except.pure,Except.ok.injEq]
      exact ⟨a,_,l,_,r,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def stage (xs : Rows) :=
  Stage.ofDecision (merge xs) (fun g s => Lowers .read xs s g) (merged xs)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem inverse (xs : Rows) (s : Source) (g : Group (Option Nat)) :
    lower .read xs s = .ok g ↔ merge xs g = .ok s := by rw [lowered,merged]

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem ordered (ok : Checked e pre xs g r) : ∃ s, Lowers .read xs s g := by
  induction ok with
  | nil => exact ⟨_,.nil⟩
  | place _ _ h => obtain ⟨_,p⟩ := h; exact ⟨_,.place p⟩
  | whole _ _ h => obtain ⟨_,p⟩ := h; exact ⟨_,.whole p⟩
  | proof _ _ h => obtain ⟨_,p⟩ := h; exact ⟨_,.term rfl p⟩
  | nested a _ _ _ l r =>
    obtain ⟨_,p⟩ := l; obtain ⟨_,q⟩ := r; exact ⟨_,.nested a p q⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem representable (h : LoanCore.Valid e [] xs g vs) :
    ∃ s, (stage xs).check (written g) = .ok s ∧
      (LoanCore.pipeline e xs).check s = .ok ⟨vs,g⟩ ∧
      LoanErase.stage.check g = .ok (LoanErase.original s) := by
  obtain ⟨s,p⟩ := ordered h.2
  have ok := (LoanCore.source e xs s ⟨vs,g⟩).mpr ⟨_,⟨by decide,h.1,p⟩,h.2⟩
  exact ⟨_,(Stage.accepts ..).mpr p,ok,LoanErase.compiled ok⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem equivalent (e : Context) (provider : Rechecks e)
    (xs : Rows) (g : Group Nat) (vs : List TupleValues.Value) :
    (LoanCore.stage e [] xs).check g = .ok vs ↔
      ∃ s, (LoanCore.pipeline e xs).check s = .ok ⟨vs,g⟩ := by
  constructor
  · intro h
    obtain ⟨s,_,p,_⟩ := representable ((Stage.accepts ..).mp h : LoanCore.Valid e [] xs g vs)
    exact ⟨s,p⟩
  · rintro ⟨_,h⟩; exact LoanCore.accepted e provider h

end Reference.Validity.LoanReplay
