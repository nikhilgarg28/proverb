import Reference.Validity.SepGroups
import Reference.Validity.LoanCases
import Reference.Validity.YieldApart

/-! The operand tree of a direct call. Component identities are evaluated places, including every index and range. Proof slots have no corresponding address. The ordinary mode at each leaf must agree with the parameter, including inside a nested tuple. -/
namespace Reference.Validity.BundleShape
open LoanShape LoanErase
open PermissionPlan (Mode)
open YieldBase

-- spec: values.place.tuple
def leaves : Tree → List Nat
  | .nil => []
  | .one i ps => i :: leaves ps
  | .node qs ps => leaves qs ++ leaves ps

-- spec: values.place.tuple
def writtenPlaces : Source → List (Mode × Nat)
  | .nil => []
  | .place m i s => (m,i) :: writtenPlaces s
  | .term _ s => writtenPlaces s
  | .nested q s => writtenPlaces q ++ writtenPlaces s

-- spec: values.place.tuple
theorem modes (h : LoanSource.Lowers m xs s g) :
    writtenPlaces s = (leaves (erase g.parts)).map (fun i => (m,i)) := by
  induction h <;> simp_all [writtenPlaces,leaves,erase,empty,one,nest,attach]

-- spec: values.place.tuple
theorem ordered (h : LoanSource.Lowers m xs s g) :
    (writtenPlaces s).map Prod.snd = leaves (original s) := by
  rw [modes h,supplied h]; simp [List.map_map,Function.comp_def]

-- spec: values.place.tuple
theorem present (h : LoanSource.Lowers m xs s g) (pos : 0 < places xs) :
    leaves (original s) ≠ [] := by
  induction h with
  | nil => cases pos
  | place | whole => simp [original,leaves]
  | term _ _ ih => exact ih pos
  | nested n _ _ left _ =>
    rw [original,leaves]; simp [left n]

-- spec: values.place.tuple
theorem components (p : Nat → SepPair.Use) (t : Tree) :
    SepGroups.uses p t = (leaves t).map p := by
  induction t <;> simp_all [leaves,SepGroups.uses]

-- spec: values.place.tuple
def typing (e : LoanRead.Context) (m : Mode) (xs : Rows) :=
  (LoanSource.stage m xs).thenDo (LoanCheck.stage e [] xs)

-- spec: values.place.tuple
theorem typed (e : LoanRead.Context) (m : Mode) (xs : Rows) (s : Source) (r : LoanCheck.Answer) :
    (typing e m xs).check s = .ok r ↔
      ∃ g, LoanSource.Valid m xs s g ∧ LoanCheck.Checked e [] xs g r := Stage.accepts ..

-- spec: values.place.tuple
theorem original_tree (ok : (typing e m xs).check s = .ok r) :
    erase r.core.parts = original s ∧ leaves (original s) ≠ [] ∧
    writtenPlaces s = (leaves (original s)).map (fun i => (m,i)) ∧ m ≠ .take := by
  obtain ⟨_,⟨m,pos,a⟩,b⟩ := (typed ..).mp ok
  exact ⟨(retained b).trans (supplied a),present a pos,by rw [modes a,supplied a],m⟩

-- spec: values.place.tuple
theorem by_value (e : LoanRead.Context) (xs : Rows) (s : Source) :
    (typing e .take xs).check s = .error (.inl ()) := by
  rw [Stage.errors]; rintro ⟨_,h,_⟩; exact h rfl

-- spec: values.place.tuple
theorem shared (e : LoanRead.Context) (xs : Rows) :
    typing e .read xs = LoanCore.pipeline e xs := rfl

end Reference.Validity.BundleShape
