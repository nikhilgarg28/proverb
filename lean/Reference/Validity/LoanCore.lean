import Reference.Validity.LoanOrder
import Reference.Validity.LoanSource

/-! At the shared Core boundary there are no holes. The
answer is exactly the tuple of values, with the input argument
unchanged. A successful source derivation admits a Core check with
that same value whenever proof synthesis produces checked terms. -/
namespace Reference.Validity.LoanCore
open LoanShape LoanRead LoanCheck TupleValues

-- spec: core.check.place-tuple.proofs
def recover : Parts (Option Nat) → Parts Nat
  | .nil => .nil
  | .one i xs => .one i (recover xs)
  | .node c ts xs => .node (recover c) (ts.filterMap id) (recover xs)

-- spec: core.check.place-tuple.proofs
theorem lifted (xs : Parts Nat) : recover (liftParts xs) = xs := by
  induction xs with
  | nil => rfl
  | one _ _ ih => rw [liftParts,recover,ih]
  | node _ ts _ l r =>
    have p : (ts.map some).filterMap id = ts := by induction ts <;> simp_all
    rw [liftParts,recover,l,r,p]

-- spec: core.check.place-tuple.proofs
theorem injective {g h : Group Nat} (eq : written g = written h) : g = h := by
  rcases g with ⟨ps,ts⟩
  rcases h with ⟨qs,us⟩
  obtain ⟨parts,terms⟩ := Group.mk.inj eq
  have p : ps = qs := by rw [← lifted ps,← lifted qs,parts]
  have inv (zs : List Nat) : (zs.map some).filterMap id = zs := by induction zs <;> simp_all
  have f : ts = us := by rw [← inv ts,← inv us,terms]
  rw [p,f]

variable (e : Context)

-- spec: core.check.place-tuple.proofs
theorem unchanged (ok : Checked e pre xs (written g) r) : r.core = g :=
  injective (LoanOrder.same e ok ⟨g,rfl⟩).symm

-- spec: core.check.place-tuple.proofs
def Valid (pre : List Value) (xs : Rows) (g : Group Nat) (vs : List Value) :=
  0 < places xs ∧ Checked e pre xs (written g) ⟨vs,g⟩

-- spec: core.check.place-tuple.proofs
def check (pre : List Value) (xs : Rows) (g : Group Nat) :=
  if 0 < places xs then Answer.values <$> run e pre xs (written g) else .error ()

-- spec: core.check.place-tuple.proofs
theorem checked (pre : List Value) (xs : Rows) (g : Group Nat) (vs : List Value) :
    check e pre xs g = .ok vs ↔ Valid e pre xs g vs := by
  simp only [check,guard_success,map_ok,executed,Valid]
  constructor
  · rintro ⟨a,⟨ys,h⟩,ok,rfl⟩
    have eq : h = g := unchanged e ok
    cases eq; exact ⟨a,ok⟩
  · exact fun ⟨a,h⟩ => ⟨a,_,h,rfl⟩

-- spec: core.check.place-tuple.proofs
def stage (pre : List Value) (xs : Rows) :=
  Stage.ofDecision (check e pre xs) (Valid e pre xs) (checked e pre xs)

-- spec: core.check.place-tuple.proofs
theorem ordered (h : Valid e pre xs g vs) :
    vs.filterMap LoanOrder.proofOf = g.terms ∧ g.terms.length = (proofs xs).length ∧
    0 < count g.parts :=
  ⟨LoanOrder.ordered e h.2,(LoanOrder.shape e h.2).2.2.2.2,
    (show count g.parts = places xs from (LoanOrder.shape e h.2).2.2.1).symm ▸ h.1⟩

-- spec: core.check.place-tuple.proofs
theorem wrong_number (pre : List Value) (m : g.terms.length ≠ (proofs xs).length) :
    (stage e pre xs).check g = .error () := by
  rw [Stage.errors]; rintro ⟨vs,v⟩; exact m (ordered e v).2.1

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem replay (provider : Rechecks e) (h : Checked e pre xs g r) :
    Checked e pre xs (written r.core) r := by
  induction h with
  | nil => exact .nil
  | place v _ ih => exact .place v ih
  | whole v _ ih => exact .whole v ih
  | proof w _ ih => exact .proof (reified e provider w) ih
  | nested a _ v _ l r => exact .nested a l v r

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def pipeline (xs : Rows) := (LoanSource.stage .read xs).thenDo (LoanCheck.stage e [] xs)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem source (xs : Rows) (s : Source) (r : Answer) :
    (pipeline e xs).check s = .ok r ↔
      ∃ g, LoanSource.Valid .read xs s g ∧ Checked e [] xs g r := Stage.accepts ..

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem accepted (provider : Rechecks e) (ok : (pipeline e xs).check s = .ok r) :
    (stage e [] xs).check r.core = .ok r.values := by
  obtain ⟨_,⟨_,a,_⟩,h⟩ := (source ..).mp ok
  exact (Stage.accepts ..).mpr ⟨a,replay e provider h⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem refused (provider : Rechecks e) (bad : (stage e [] xs).check g = .error ())
    (ok : (pipeline e xs).check s = .ok r) : r.core ≠ g := by
  rintro rfl
  cases (accepted e provider ok).symm.trans bad

end Reference.Validity.LoanCore
