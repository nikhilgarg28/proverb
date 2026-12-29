import Reference.Validity.FieldRepack

/-! The Ring and Buf cases at the already typed field boundary.
The indices are observations of sibling values. In these examples
the unchanged constructors and types are fixed by the declarations.
The provider here recognizes identical numbers only. -/
namespace Reference.Validity.FieldCases
open FieldOpening FieldFreeze TupleReads TupleValues
open VersionRead (Tree refs)

-- spec: values.open.dependent types.tuple.dependent
def world : World := ⟨id,id,id⟩

-- spec: values.open.dependent
def head : Tree (Option Nat) → Nat
  | .rigid n => n
  | .ref _ => 0
  | .app f _ => head f

-- spec: values.open.dependent perm.index-eq
def shape (t : Expected) : FieldIndices.Shape :=
  ⟨head t.type,(refs t.type).map fun v => v.getD 0⟩

-- spec: values.open.dependent perm.index-eq
def same : Stage FieldIndices.Pair Unit Unit :=
  Stage.ofDecision (fun z => if z.1 = z.2 then .ok () else .error ())
    (fun z _ => z.1 = z.2)
    (by intro z u; cases u; simp)

-- spec: values.open.dependent perm.index-eq
def rules : FieldIndices.Rules := ⟨shape,same⟩

-- spec: values.open.dependent
def field (tag : Nat) : Field := ⟨.take,.runtime,.rigid tag⟩

-- spec: values.open.dependent
def inv : Field := ⟨.take,.proof,
  .app (.app (.rigid 4) (.ref ⟨.slot 1,false⟩)) (.ref ⟨.slot 2,false⟩)⟩

-- spec: values.open.dependent
def data (n : Nat) := Value.runtime n n

-- spec: values.open.dependent
def ring (n : Nat) : Whole :=
  [(field 1,data 0),(field 2,data 1),(field 2,data n),(inv,.proof 0)]

-- spec: values.open.dependent core.check.call.part
theorem triggered (n : Nat) :
    enter world .assign 2 (ring n) = .opened (freeze world (ring n)) ∧
    enter world .exclusive 2 (ring n) = .opened (freeze world (ring n)) ∧
    enter world .assign 0 (ring n) = .intact (ring n) ∧
    enter world .move 0 (ring n) = .opened (freeze world (ring n)) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: values.open.dependent
def changed (old now : Nat) :=
  (freeze world (ring old)).set 2 ⟨field 2,data now,⟨.take,.runtime,.rigid 2⟩⟩

-- spec: values.open.dependent perm.index-eq
theorem obligations (n m : Nat) (diff : n ≠ m) :
    FieldIndices.holes ⟨4,[1,n]⟩ ⟨4,[1,m]⟩ = .ok [(n,m)] :=
  (FieldIndices.generated ..).mpr ⟨rfl,.same (.different diff .nil)⟩

-- spec: values.open.dependent perm.index-eq
theorem different (n m : Nat) (diff : n ≠ m) :
    3 ∈ FieldClose.report rules world (changed n m) := by
  rw [FieldClose.precise]
  refine ⟨⟨inv,.proof 0,expected world ((ring n).map Prod.snd) inv⟩,rfl,?_⟩
  intro ok
  exact diff (FieldIndices.necessary rules ok (i := 1) rfl rfl diff)

-- spec: values.open.dependent
theorem stale_field :
    FieldClose.close rules world (changed 2 3) = .error [3] := rfl

-- spec: values.open.dependent
theorem repaired (old now : Nat) :
    FieldClose.close rules world ((changed old now).set 3
      ⟨inv,.proof 0,expected world ((ring now).map Prod.snd) inv⟩) = .ok (ring now) :=
  FieldClose.untouched rules world (ring now)

-- spec: values.open.dependent
theorem drop_one (n cap : Nat) (head_ok : 1 < cap) (len_ok : n+1 ≤ cap) :
    (1 < cap ∧ n ≤ cap) ∧ FieldClose.close rules world ((changed (n+1) n).set 3
      ⟨inv,.proof 0,expected world ((ring n).map Prod.snd) inv⟩) = .ok (ring n) :=
  ⟨⟨head_ok,Nat.le_of_succ_le len_ok⟩,repaired ..⟩

-- spec: values.open.dependent core.check.call.part
def nestedInv : Field := ⟨.take,.proof,.app (.rigid 5) (.ref ⟨.slot 0,false⟩)⟩

-- spec: values.open.dependent core.check.call.part
def buf : Whole := [(field 3,data 8),(nestedInv,.proof 0)]

-- spec: values.open.dependent core.check.call.part
theorem nested_stale :
    path .assign [level buf 0,⟨[field 2,field 2],0⟩] = [true,false] ∧
    path .exclusive [level buf 0,⟨[field 2,field 2],0⟩] = [true,false] ∧
    FieldClose.close rules world
      ((freeze world buf).set 0 ⟨field 3,data 9,⟨.take,.runtime,.rigid 3⟩⟩) = .error [1] :=
  ⟨rfl,rfl,rfl⟩

-- spec: values.open.dependent values.open.close
theorem moved :
    (FieldRepack.stage rules world).check [.moved] = .error (.inl ()) := by
  rw [FieldRepack.missing]
  intro h; exact h _ List.mem_cons_self .here

-- spec: values.open.dependent values.open.close
theorem stale_after_init :
    (FieldRepack.stage rules world).check ((changed 2 3).map (.whole .plain ·)) =
      .error (.inr [3]) := by
  rw [FieldRepack.stale]
  exact ⟨_,(FieldRepack.collected ..).mp (FieldRepack.whole ..),
    (FieldClose.refused ..).mp stale_field⟩

-- spec: values.open.dependent types.struct.dependent
def range (tag : Nat) : Field :=
  ⟨.take,.permission,.app (.rigid tag) (.ref ⟨.slot 0,false⟩)⟩

-- spec: values.open.dependent
def buffer (n : Nat) : Whole :=
  [(field 2,data n),(range 6,.permission 1 0),(range 7,.permission 2 0)]

-- spec: values.open.dependent perm.index-eq
theorem two_ranges :
    let length := (freeze world (buffer 1)).set 0
      ⟨field 2,data 2,⟨.take,.runtime,.rigid 2⟩⟩
    let grown := length.set 1
      ⟨range 6,.permission 3 0,expected world ((buffer 2).map Prod.snd) (range 6)⟩
    let rest := grown.set 2
      ⟨range 7,.permission 4 0,expected world ((buffer 2).map Prod.snd) (range 7)⟩
    FieldClose.close rules world length = .error [1,2] ∧
    FieldClose.close rules world grown = .error [2] ∧
    FieldClose.close rules world rest = .ok
      [(field 2,data 2),(range 6,.permission 3 0),(range 7,.permission 4 0)] :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.FieldCases
