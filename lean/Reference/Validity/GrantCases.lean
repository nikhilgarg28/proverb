import Reference.Validity.GrantRecord
import Reference.Validity.GrantView
import Reference.Validity.CharterExamples

/-! Right uses the one-element Piece charter. Type 0 is bool and 1 is u32. The extra carrier constraint belongs to BoundedRight, independently of Piece. These are the permission obligations of the programs, including the actual asset mismatch after the second Create. -/
namespace Reference.Validity.GrantCases
open Proverb StakeStore GrantRecord CharterExamples

-- spec: perm.define
abbrev piece : Charter Unit where
  join a _ := a
  valid _ := True
  empty := ()
  comm a b := by cases a; cases b; rfl
  assoc _ _ _ := rfl
  unit _ := rfl
  valid_part _ _ _ := trivial
  valid_empty := trivial

attribute [local instance] piece

-- spec: perm.define
def env : Env := ⟨eligible,[⟨7,0⟩]⟩

-- spec: perm.define
def first := issue initial ()

-- spec: perm.define
def again := issue first ()

-- spec: perm.define
def right : Instance := ⟨0,[],wrap 3 0 0⟩

-- spec: perm.define
def bounded (c : Nat) : Instance := ⟨c,[7],wrap 3 0 0⟩

-- spec: perm.define
def packed : Instance :=
  ⟨0,[],{ wrap 3 0 42 with owned := ⟨3,1,0⟩ }⟩

-- spec: perm.define
def p : GrantShare.Slot := ⟨⟨3,0⟩,0⟩

-- spec: perm.define
def q : GrantShare.Slot := ⟨⟨3,1⟩,0⟩

-- spec: perm.define perm.deed perm.rules
theorem nominal :
    StakeCertificate.Permitted initial (.create ()) ⟨first,.created 0 ()⟩ ∧
    (stage env).check right = .ok right ∧
    Represents env first [p] (fun _ => ()) 0 right ∧
    CharterAccess.pass eligible ⟨.erased,right.value.declared,.shared,.shared,right.value⟩ =
      .ok (some right.value) ∧
    StakeCertificate.Permitted first (.validate ⟨0,0⟩) ⟨first,.validated ()⟩ ∧
    StakeCertificate.Permitted first (.create ()) ⟨again,.created 1 ()⟩ ∧
    CharterAccess.pass eligible ⟨.erased,right.value.declared,.owned,.owned,right.value⟩ =
      .ok none := by
  have ok : (stage env).check right = .ok right := rfl
  have support : Represents env first [p] (fun _ => ()) 0 right :=
    ⟨⟨rfl,rfl⟩,rfl,.head _,rfl,rfl⟩
  have inv : Safe first := (created start ()).mpr trivial
  have borrow := retained env first [p] (fun _ => ()) inv ((stage env).accepts _ _ |>.mp ok) support
  exact ⟨⟨_,.create,trivial⟩,ok,support,rfl,borrow.1,⟨_,.create,borrow.2⟩,rfl⟩

-- spec: perm.define perm.deed perm.asset
theorem other_asset :
    Represents env again [p,q] (fun _ => ()) 0 packed ∧
    packed.value.payload = 42 ∧ packed.value.declared.stake = packed.value.owned.stake ∧
    first.next ≠ 0 ∧ (stage env).check packed = .error () :=
  ⟨⟨⟨rfl,rfl⟩,rfl,.tail _ (.head _),rfl,rfl⟩,rfl,rfl,Nat.succ_ne_zero _,
    apart env packed (by decide)⟩

-- spec: perm.define
theorem constraint :
    (stage env).check (bounded 0) = .ok (bounded 0) ∧
    (stage env).check (bounded 1) = .error () ∧
    (stage env).check { bounded 1 with constraints := [] } =
      .ok { bounded 1 with constraints := [] } :=
  ⟨rfl,missing env _ (.head _) (by decide),rfl⟩

-- spec: perm.define perm.deed
theorem observed :
    let c : GrantShare.Context Unit := ⟨3,eligible,again,[p]⟩
    (GrantShare.stage c).check p = .ok ⟨⟨3,0⟩,()⟩ ∧
    (GrantShare.stage c).check q = .error () ∧
    (GrantShare.stage {c with held := [q]}).check q = .ok ⟨⟨3,1⟩,()⟩ := ⟨rfl,rfl,rfl⟩

-- spec: perm.define perm.deed
theorem repeated :
    let w := GrantView.support (issue (initial : State GrantLife.Phase) .live) [GrantView.position 0]
    let d := GrantLibrary.Definition.both GrantView.source GrantView.source
    (GrantBundle.stage w).check ⟨d,[GrantView.position 0, GrantView.position 0]⟩ = .error () :=
  rfl

end Reference.Validity.GrantCases
