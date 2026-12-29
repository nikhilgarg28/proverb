import Reference.Check
import Reference.Validity.CopyDiscard

/-! The source type checker's query reads resolved class names. A Copy
mark and a relaxation of Discard are independent observations of the
written bounds. -/
namespace Reference.Validity.AssociatedBounds
open Reference.Types

-- spec: gen.assoc.copy gen.assoc.discard
def resolution (tf : TFile) (bound : Nat) : Option RDef :=
  ((tf.src.child bound "PathType").bind fun p => (segments tf.src p).1.back?).bind fun t => tf.names[t]?

-- spec: gen.assoc.copy gen.assoc.discard
def Marks (tf : TFile) (b : Nat) (name : String) : Prop :=
  ∃ m, resolution tf b = some (.builtin m name) ∨ resolution tf b = some (.planned m name)

-- spec: gen.assoc.copy gen.assoc.discard
def Written (tf : TFile) (n : Nat) : Array Nat :=
  ((tf.src.child n "Bounds").map tf.src.nodes).getD #[]

-- spec: gen.assoc.copy gen.assoc.discard
def Relaxes (tf : TFile) (b : Nat) : Prop :=
  Marks tf b "Discard" ∧ tf.src.has b "Question" = true

/-- One iteration of the existing source query, retaining its actual
control flow so the link to the production function is definitional. -/
-- spec: gen.assoc.copy gen.assoc.discard
private def step (tf : TFile) (b : Nat) (s : Bool × Bool) : Id (ForInStep (Bool × Bool)) :=
  match resolution tf b with
  | some (.builtin _ "Copy") | some (.planned _ "Copy") => pure (.yield (true,s.2))
  | some (.builtin _ "Discard") | some (.planned _ "Discard") =>
    if tf.src.has b "Question" then pure (.yield (s.1,false)) else pure (.yield s)
  | _ => pure (.yield s)

-- spec: gen.assoc.copy gen.assoc.discard
theorem loop (w : World) (fi n : Nat) :
    let tf := w.files[fi]!
    Queries.associatedClass w fi n = Id.run (forIn (Written tf n) (false,true) (step tf)) := by
  rfl

-- spec: gen.assoc.copy gen.assoc.discard
private theorem marked {r : Option RDef} {name : String} :
    (∃ m, r = some (.builtin m name) ∨ r = some (.planned m name)) ↔
      match r with
      | some (.builtin _ n) | some (.planned _ n) => n = name
      | _ => False := by
  cases r with
  | none => simp
  | some d => cases d <;> simp [eq_comm]

-- spec: gen.assoc.copy gen.assoc.discard
theorem transition (tf : TFile) (b : Nat) (s : Bool × Bool) :
    ∃ c d, step tf b s = .yield (c,d) ∧
      (c = true ↔ s.1 = true ∨ Marks tf b "Copy") ∧
      (d = true ↔ s.2 = true ∧ ¬Relaxes tf b) := by
  simp only [Relaxes, Marks, marked]
  unfold step
  cases h : resolution tf b with
  | none => simp [Pure.pure]
  | some d =>
    cases d <;> try solve | simp [Pure.pure]
    all_goals rename_i m n
    all_goals by_cases cp : n = "Copy"
    all_goals by_cases ds : n = "Discard"
    all_goals cases q : tf.src.has b "Question"
    all_goals simp_all [Pure.pure]

-- spec: gen.assoc.copy gen.assoc.discard
theorem all_bounds (tf : TFile) (xs : List Nat) (s : Bool × Bool) :
    let out := Id.run (forIn xs s (step tf))
    (out.1 = true ↔ s.1 = true ∨ ∃ b ∈ xs, Marks tf b "Copy") ∧
      (out.2 = true ↔ s.2 = true ∧ ∀ b ∈ xs, ¬Relaxes tf b) := by
  induction xs generalizing s with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨c, d, result, cp, ds⟩ := transition tf b s
    simp only [List.forIn_cons, result, Id.run, Bind.bind]
    have tail := ih (c,d)
    simp only [Id.run] at tail
    rw [tail.1, tail.2, cp, ds]
    simp [or_assoc, and_assoc]

-- spec: gen.assoc.copy gen.assoc.discard
theorem query (w : World) (fi n : Nat) :
    let tf := w.files[fi]!
    let out := Queries.associatedClass w fi n
    (out.1 = true ↔ ∃ b ∈ Written tf n, Marks tf b "Copy") ∧
      (out.2 = true ↔ ∀ b ∈ Written tf n, ¬Relaxes tf b) := by
  dsimp only
  rw [loop, ← Array.forIn_toList]
  simpa using all_bounds _ (Written w.files[fi]! n).toList (false,true)

/-- A total decision on an associated type declaration in a located source
file. The output has two independent class flags. -/
-- spec: gen.assoc.copy gen.assoc.discard
def stage (w : World) : Stage {i : Nat × Nat //
    i.1 < w.files.size ∧ w.files[i.1]!.src.kind i.2 = "TypeItem"} (Bool × Bool) Empty where
  valid i flags :=
    let tf := w.files[i.val.1]!
    (flags.1 = true ↔ ∃ b ∈ Written tf i.val.2, Marks tf b "Copy") ∧
      (flags.2 = true ↔ ∀ b ∈ Written tf i.val.2, ¬Relaxes tf b)
  rejects _ e := nomatch e
  check i := .ok (Queries.associatedClass w i.val.1 i.val.2)
  accepts i flags := by
    simp only [Except.ok.injEq]
    obtain ⟨copy, discard⟩ := query w i.val.1 i.val.2
    constructor
    · rintro rfl
      exact ⟨copy, discard⟩
    · rintro ⟨c, d⟩
      exact Prod.ext (Bool.eq_iff_iff.mpr (copy.trans c.symm))
        (Bool.eq_iff_iff.mpr (discard.trans d.symm))
  errors _ e := nomatch e

-- spec: gen.assoc.copy gen.assoc.discard
theorem compatible (w : World) (fi n : Nat) :
    let tf := w.files[fi]!
    let out := Queries.associatedClass w fi n
    (out.1 = true → out.2 = true) ↔
      ¬((∃ b ∈ Written tf n, Marks tf b "Copy") ∧ ∃ b ∈ Written tf n, Relaxes tf b) := by
  obtain ⟨copy, discard⟩ := query w fi n
  constructor
  · intro law both
    obtain ⟨cp, b, m, relax⟩ := both
    exact (discard.mp (law (copy.mpr cp))) b m relax
  · intro neither cp
    exact discard.mpr (fun b m relax => neither ⟨copy.mp cp, b, m, relax⟩)

/-- The lookup used by the source type checker needs a located trait, a
type member with that name, and a resolved Copy bound on that member. -/
-- spec: gen.assoc.copy
theorem member_lookup (w : World) (owner name : String) :
    declaresCopyPart w owner name = true ↔
      ∃ fi n, w.locate owner = some (fi,n) ∧
        let tf := w.files[fi]!
        ∃ a ∈ ((tf.src.child n "ItemList").map tf.src.nodes).getD #[],
          tf.src.kind a = "TypeItem" ∧ (tf.src.child a "Ident").map tf.src.text = some name ∧
          ∃ b ∈ Written tf a, Marks tf b "Copy" := by
  cases loc : w.locate owner with
  | none => simp [declaresCopyPart, loc]
  | some pair =>
    obtain ⟨fi,n⟩ := pair
    simp only [declaresCopyPart, loc, Option.any_some, Option.some.injEq, Prod.mk.injEq,
      ← Array.any_toList, List.any_eq_true, Array.mem_toList_iff, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨a, ma, ⟨kind, ident⟩, cp⟩
      exact ⟨_, _, ⟨rfl,rfl⟩, a, ma, kind, ident, (query w fi a).1.mp cp⟩
    · rintro ⟨fi', n', ⟨rfl,rfl⟩, a, ma, kind, ident, cp⟩
      exact ⟨a, ma, ⟨kind, ident⟩, (query w _ a).1.mpr cp⟩

/-- The diagnostic selects exactly the name of the member with the two conflicting written bounds. -/
-- spec: gen.assoc.copy gen.assoc.discard types.class.copy gen.assoc
theorem conflict (w : World) (fi m tok : Nat) :
    let tf := w.files[fi]!
    associatedClassConflict w fi m = some tok ↔
      tf.src.kind m = "TypeItem" ∧ (∃ b ∈ Written tf m, Marks tf b "Copy") ∧
      (∃ b ∈ Written tf m, Relaxes tf b) ∧ tf.src.child m "Ident" = some tok := by
  dsimp only
  obtain ⟨cp, ds⟩ := query w fi m
  have relax : (Queries.associatedClass w fi m).2 = false ↔
      ∃ b ∈ Written w.files[fi]! m, Relaxes w.files[fi]! b := by
    rw [← Bool.not_eq_true, ds]
    simp
  rw [← cp, ← relax]
  cases flags : Queries.associatedClass w fi m with
  | mk c d =>
    by_cases ty : w.files[fi]!.src.kind m = "TypeItem" <;> cases c <;> cases d <;>
      simp [associatedClassConflict, flags, ty, guard, failure, Alternative.failure, Option.bind]

end Reference.Validity.AssociatedBounds
