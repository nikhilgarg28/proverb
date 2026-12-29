import Reference.Validity.FieldClose
import Reference.Validity.ImplicitPack

/-! At each record boundary the existing initialization judgment
supplies the child values. Reconstructed children carry their field
declaration and the type at which they are held. The dependent check
then decides if the enclosing place may close. -/
namespace Reference.Validity.FieldRepack
open FieldFreeze FieldVisits ScopeEnd

-- spec: values.open.dependent values.open.close types.tuple.dependent
def Gathered (fs : List (Tree Cell)) (xs : List Cell) :=
  ∃ ps : List (Tree Cell × Cell), ps.map Prod.fst = fs ∧ ps.map Prod.snd = xs ∧
    ∀ p ∈ ps, ImplicitPack.Built p.1 p.2

-- spec: values.open.dependent values.open.close types.tuple.dependent
def collect (fs : List (Tree Cell)) : Except Unit (List Cell) :=
  match gather (fs.map ImplicitPack.pack) with
  | none => .error ()
  | some xs => .ok xs

-- spec: values.open.dependent values.open.close types.tuple.dependent
theorem collected (fs : List (Tree Cell)) (xs : List Cell) :
    collect fs = .ok xs ↔ Gathered fs xs := by
  have iff := mapped ImplicitPack.pack fs ImplicitPack.Built
    (fun x _ => ImplicitPack.built x) xs
  rw [Gathered,← iff,collect]
  cases gather (fs.map ImplicitPack.pack) <;> simp

-- spec: values.open.dependent values.open.close
theorem present (fs : List (Tree Cell)) :
    (∃ xs, Gathered fs xs) ↔ ∀ f ∈ fs, ¬Inside .moved f := by
  simp only [Gathered,← mapped ImplicitPack.pack fs ImplicitPack.Built
    (fun x _ => ImplicitPack.built x),total,← ImplicitPack.initialized,ImplicitPack.built]

-- spec: values.open.dependent values.open.close
def initialized := Stage.ofDecision collect Gathered collected

variable (p : FieldIndices.Rules) (w : TupleValues.World)

-- spec: values.open.dependent values.open.close types.tuple.dependent
def stage := initialized.thenDo (FieldClose.stage p w)

-- spec: values.open.dependent values.open.close types.tuple.dependent
theorem checked (fs : List (Tree Cell)) (ys : Whole) :
    (stage p w).check fs = .ok ys ↔
      ∃ xs, Gathered fs xs ∧ FieldClose.Ready p w xs ∧ xs.map erase = ys := Stage.accepts ..

-- spec: values.open.dependent values.open.close
theorem missing (fs : List (Tree Cell)) :
    (stage p w).check fs = .error (.inl ()) ↔ ¬ ∀ f ∈ fs, ¬Inside .moved f := by
  rw [Stage.errors,← present]; rfl

-- spec: values.open.dependent values.open.close
theorem stale (fs : List (Tree Cell)) (ns : List Nat) :
    (stage p w).check fs = .error (.inr ns) ↔
      ∃ xs, Gathered fs xs ∧ FieldClose.Labels p w xs ns := Stage.errors ..

-- spec: values.open.dependent values.open.close types.tuple.dependent
theorem agrees (ok : (stage p w).check fs = .ok ys)
    (use : ImplicitPack.Use) (d : Duty) (ticket : LinearHome.Parent) (build : Whole → Cell) :
    ImplicitPack.close ⟨use,.opened d ticket (fun xs => build (xs.map erase)) fs⟩ =
      .ok (use,.whole d (build ys)) := by
  obtain ⟨_,⟨ps,rfl,rfl,h⟩,_,rfl⟩ := (checked ..).mp ok
  exact (ImplicitPack.closed ..).mpr ⟨_,.record h,rfl⟩

-- spec: values.open.dependent values.open.close types.tuple.dependent
theorem whole (xs : List Cell) (d : Duty) :
    collect (xs.map (.whole d ·)) = .ok xs := by
  have eq : gather ((xs.map (.whole d ·)).map ImplicitPack.pack) = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,ImplicitPack.pack,gather,ih]; rfl
  rw [collect,eq]

-- spec: values.open.dependent values.open.close types.tuple.dependent
theorem roundtrip (xs : Whole) (d : Duty) :
    (stage p w).check ((freeze w xs).map (.whole d ·)) = .ok xs :=
  (checked ..).mpr ⟨_,(collected ..).mp (whole ..),
    (FieldClose.closed ..).mp (FieldClose.untouched ..)⟩

end Reference.Validity.FieldRepack
