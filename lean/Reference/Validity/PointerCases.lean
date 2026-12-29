import Reference.Validity.PointerIdentity

/-! Models of the pointer fixtures. The same addresses may occur after
retirement, at a block boundary, and within one zero-stride array. -/
namespace Reference.Validity.PointerCases
open PointerSpace PointerOrder PointerIdentity PointerCall

-- spec: gen.std.pointer
def args {w : Placement} (p q : Ptr w) (rights : List Loc) :
    EqualityCall.Operands (Ptr w) (List Loc) := ⟨fun _ => p,fun _ => q,rights⟩

-- spec: gen.std.pointer
theorem without_rights {w : Placement} (p q : Ptr w) (t : Nat) :
    let run := (pipeline (args p q [])).check
    run (.compare (.data t) (.data t) .partialEq) = .ok (.inl ((view w).eq p q),[]) ∧
    run (.compare (.data t) (.data t) .partialOrd) = .ok (.inr (some (cmp w p q)),[]) := by
  simp only [pipeline,Stage.thenDo,PointerCall.stage,Stage.ofDecision,select,
    EqualityCall.prepare,↓reduceIte]
  exact ⟨rfl,rfl⟩

-- spec: gen.std.pointer
theorem cross {w : Placement} (p q : Ptr w) (t u : Nat) (neq : t ≠ u)
    (g : TupleCatalog.Runtime) :
    (pipeline (args p q [])).check (.compare (.data t) (.data u) g) = .error (.inl ()) := by
  apply (refused ..).mpr
  rintro ⟨_,_,h⟩
  cases h
  exact neq rfl

-- spec: gen.std.pointer mem.addr mem.model
def reused : Placement := fun _ => 8192

-- spec: gen.std.pointer mem.cell.identity mem.addr mem.model
def cell (block origin : Nat) : Ptr reused :=
  ⟨⟨⟨block,0⟩,⟨origin,[]⟩,0⟩,Nat.zero_lt_succ 8191⟩

-- spec: gen.std.pointer mem.cell.identity mem.addr mem.model
theorem reuse :
    let p := cell 1 5
    let q := cell 2 6
    (view reused).eq p q = true ∧ cmp reused p q = .eq ∧
    p.val.cell ≠ q.val.cell ∧ p.val.block.blk ≠ q.val.block.blk ∧
    access [q.val] p.val = .error () :=
  ⟨rfl,rfl,by decide,by decide,rfl⟩

-- spec: gen.std.pointer mem.cell.identity mem.addr
theorem identity_fails :
    ¬ (∀ p q : Ptr reused, (view reused).eq p q = true → p = q) ∧
    ¬ Structural.Law (view reused) ∧ ¬ Equivalence.ExactLaws (view reused).rel := by
  have bad : cell 1 5 ≠ cell 2 6 := by decide
  exact ⟨fun all => bad (all _ _ rfl),fun h => bad (h.identical _ _ rfl),
    fun h => bad (h.exact _ _ rfl)⟩

-- spec: gen.std.pointer mem.addr
def adjacent : Placement := fun k => if k = 0 then 8192 else 8200

-- spec: gen.std.pointer mem.addr
theorem boundary :
    let endPtr : Ptr adjacent := ⟨⟨⟨0,8⟩,⟨0,[]⟩,1⟩,by decide⟩
    let startPtr : Ptr adjacent := ⟨⟨⟨1,0⟩,⟨1,[]⟩,0⟩,by decide⟩
    let extent := fun _ : Nat => 8
    word adjacent endPtr = word adjacent startPtr ∧
    ¬ endPtr.val.block.off < extent endPtr.val.block.blk ∧
    startPtr.val.block.off < extent startPtr.val.block.blk ∧
    access [startPtr.val] endPtr.val = .error () :=
  ⟨rfl,by decide,by decide,rfl⟩

-- spec: gen.std.pointer mem.model
def reversed : Placement := fun k => if k = 0 then 8200 else 8192

-- spec: gen.std.pointer mem.model
theorem across_runs :
    let a : Loc := ⟨⟨0,0⟩,⟨2,[]⟩,0⟩
    let b : Loc := ⟨⟨1,0⟩,⟨3,[]⟩,0⟩
    cmp adjacent ⟨a,by decide⟩ ⟨b,by decide⟩ = .lt ∧
    cmp reversed ⟨a,by decide⟩ ⟨b,by decide⟩ = .gt := ⟨rfl,rfl⟩

end Reference.Validity.PointerCases
