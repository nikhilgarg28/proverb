import Reference.Validity.SepFootprint
import Reference.Validity.PermissionPlan

/-! One ordered comparison. Shared reads generate no proof,
including for identical places. Every other pair needs either a
structural distinction or the proof at its first different index
or range. A blocked comparison has no remedy. -/
namespace Reference.Validity.SepPair
open SepPath SepFootprint
open PermissionPlan (Mode)

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
structure Use where
  place : Place
  mode : Mode

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
abbrev Pair := Use × Use

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def Shared (p : Pair) := p.1.mode = .read ∧ p.2.mode = .read

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
inductive Requires (p : Pair) : Option Goal → Prop where
  | shared : Shared p → Requires p none
  | separate : Verdict p.1.place p.2.place .apart → Requires p none
  | proof : ¬ Shared p → Verdict p.1.place p.2.place (.proof g) → Requires p (some g)

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def issue : Option Result → Except Unit (Option Goal)
  | some .apart => .ok none
  | some (.proof g) => .ok (some g)
  | _ => .error ()

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def resolve (p : Pair) :=
  if p.1.mode = .read ∧ p.2.mode = .read then .ok none
  else issue (SepPath.compare p.1.place p.2.place)

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
theorem resolved (p : Pair) (q : Option Goal) :
    resolve p = .ok q ↔ Requires p q := by
  unfold resolve
  constructor
  · split
    · intro h; cases h; exact .shared (by assumption)
    · rename_i ne
      cases d : SepPath.compare p.1.place p.2.place with
      | none => intro h; cases h
      | some r =>
        have h := (compared ..).mp d
        cases r <;> intro a <;> cases a
        · exact .separate h
        · exact .proof ne h
  · intro h
    cases h with
    | shared both => unfold Shared at both; rw [ite_eq_left both]
    | separate apart => rw [(compared ..).mpr apart]; split <;> rfl
    | proof ne d => unfold Shared at ne; rw [ite_eq_right ne,(compared ..).mpr d]; rfl

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def stage := Stage.ofDecision resolve Requires resolved

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
theorem conflict {x y : Use} (root : x.place.root = y.place.root)
    (paths : SepTyped.Contains x.place.path y.place.path ∨
      SepTyped.Contains y.place.path x.place.path) (exclusive : ¬Shared (x,y)) :
    stage.check (x,y) = .error () := by
  have eq : SepPath.compare x.place y.place = some .blocked := by
    rw [SepPath.compare,ite_eq_left root,SepTyped.blocked]; exact paths
  change (resolve (x,y)).mapError _ = _
  simp only [resolve,ite_eq_right (show ¬(x.mode = .read ∧ y.mode = .read) from exclusive),eq]
  rfl

-- spec: core.check.apart values.exclusive.fields
theorem fields (root : Nat) (pre xs ys : Path) (a b : Mode) (ne : i ≠ j) :
    stage.check (⟨⟨root,pre ++ .field i :: xs⟩,a⟩,⟨⟨root,pre ++ .field j :: ys⟩,b⟩) =
      .ok none := by
  rw [Stage.accepts]
  exact .separate (.inr ⟨rfl,(classified ..).mp (SepTyped.siblings _ _ _ ne)⟩)

-- spec: core.check.apart values.exclusive.elements
theorem elements (root : Nat) (pre xs ys : Path) (ne : i ≠ j) :
    stage.check (⟨⟨root,pre ++ .elem i :: xs⟩,.write⟩,⟨⟨root,pre ++ .elem j :: ys⟩,.write⟩) =
      .ok (some (.different i j)) := by
  rw [Stage.accepts]
  exact .proof (fun h => by cases h.1) (.inr ⟨rfl,(classified ..).mp (SepTyped.elements _ _ _ ne)⟩)

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields values.exclusive
theorem protected_pair (v : Valuation) (h : Requires p q) (ok : ∀ g ∈ q, Holds v g)
    (touch : Share v p.1.place p.2.place) : Shared p := by
  cases h with
  | shared s => exact s
  | separate d => exact (safe v d trivial touch).elim
  | proof _ d => exact (safe v d (ok _ rfl) touch).elim

end Reference.Validity.SepPair
