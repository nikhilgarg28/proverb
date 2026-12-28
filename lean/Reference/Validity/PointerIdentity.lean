import Reference.Validity.PointerCall
import Reference.Validity.TransportCases

/-! A pointer may be copied before or after its target goes away.
Its identity comes from the creation history and path. Authority is
an independent input at the point of access. -/
namespace Reference.Validity.PointerIdentity
open PointerSpace PointerOrder

variable {w : Placement} (p q : Ptr w) {S : Type}

-- spec: mem.cell.identity gen.std.pointer
def copy (s : S) := (p,s)

-- spec: mem.cell.identity gen.std.pointer
theorem copied (s : S) :
    copy p s = (p,s) ∧ (copy p s).1.val.cell = p.val.cell ∧
    word w (copy p s).1 = word w p := ⟨rfl,rfl,rfl⟩

-- spec: mem.cell.identity
theorem identity (a b : Loc) :
    a.cell = b.cell ↔ a.cell.origin = b.cell.origin ∧ a.cell.path = b.cell.path := by
  generalize a.cell = x
  generalize b.cell = y
  cases x
  cases y
  simp

-- spec: mem.cell.identity
theorem fresh {R : Type} [Proverb.Charter R] {x y : Proverb.Charter.World R}
    (path : Proverb.Charter.WorldSteps x y)
    (issued : p.val.cell.origin ∈ x.issued) (new : q.val.cell.origin ∉ y.issued) :
    p.val.cell ≠ q.val.cell :=
  fun h => Proverb.Charter.no_reuse path issued new (congrArg Proverb.CellId.origin h)

-- spec: mem.cell.identity gen.std.pointer
theorem cannot_substitute {I : Type} [DecidableEq I] (val : I → Ptr w)
    (a b : I) (different : (val a).val.cell ≠ (val b).val.cell)
    (qs : List (TransportStep.Request val)) (equal : (view w).eq (val a) (val b) = true) :
    TransportPlan.requireType val qs [a] [b] = .error () :=
  TransportCases.no_address_cast val (fun p => p.val.cell) (word w) a b different qs
    ((addresses w _ _).1.mp equal)

/- The list projects already usable rights for a fixed kind of access.
   The grant, fraction and type rules determine which rights are usable. -/
-- spec: mem.cell.identity
def access (held : List Loc) (l : Loc) : Except Unit Loc :=
  if l ∈ held then .ok l else .error ()

-- spec: mem.cell.identity
theorem exact_right (held : List Loc) (l out : Loc) :
    access held l = .ok out ↔ l ∈ held ∧ out = l := by
  by_cases h : l ∈ held <;> simp [access,h,eq_comm]

-- spec: mem.cell.identity
def stage (held : List Loc) : Stage Loc Loc Unit :=
  Stage.ofDecision (access held) (fun l out => l ∈ held ∧ out = l) (exact_right held)

-- spec: mem.cell.identity gen.std.pointer
theorem no_right (held : List Loc) (l : Loc) (different : ∀ h ∈ held, h.cell ≠ l.cell) :
    access held l = .error () := by
  have absent : l ∉ held := fun h => different l h rfl
  simp [access,absent]

-- spec: mem.cell.identity gen.std.pointer
theorem no_gain (args : EqualityCall.Operands (Ptr w) S) (held : S → List Loc)
    (r : PointerCall.Request) (out : PointerCall.Answer × S)
    (ok : (PointerCall.pipeline args).check r = .ok out) :
    access (held out.2) = access (held args.state) :=
  congrArg (fun s => access (held s)) (PointerCall.unchanged args r out ok)

-- spec: mem.cell.identity
def erase {W : Type} (encode : BlockAddr → W) (xs : List (Ptr w)) (s : S) :=
  (xs.map fun x => encode x.val.block,s)

-- spec: mem.cell.identity
theorem erased {W : Type} (encode : BlockAddr → W) (xs : List (Ptr w)) (s : S) :
    erase encode xs s = ((xs.map fun p => p.val.block).map encode,s) ∧
      (erase encode xs s).1.length = xs.length := by
  simp [erase,List.map_map,Function.comp_def]

-- spec: mem.cell.identity gen.std.pointer mem.model
theorem runtime (xs : List (Ptr w)) (s : S) :
    erase (place w) xs s = (xs.map (word w),s) := rfl

end Reference.Validity.PointerIdentity
