import Reference.Validity.CharterAdmission
import Reference.Validity.StakeHistory

/-! An erased Reader method infers the asset from a written borrow.
A named index instead checks against that borrow. Known equalities
are already applied to the indices. In particular an opaque relay may
return an unknown index even when its body passes the same value. -/
namespace Reference.Validity.CharterReader
open Proverb Proverb.Charter StakeStore StakePlan StakeCertificate

-- spec: perm.charter
structure Argument where
  carrier : Nat
  key : Nat
  stake : Nat
  deriving DecidableEq

-- spec: perm.charter
structure Call where
  receiver : Nat
  named : Option (Nat × Nat)
  held : Argument

-- spec: perm.charter fn.contract.determined
def Valid (c : Call) (a : Argument) :=
  c.held = a ∧ c.receiver = a.carrier ∧ ∀ p ∈ c.named, p = (a.key,a.stake)

-- spec: perm.charter fn.contract.determined
def inspect (c : Call) : Except Unit Argument :=
  if c.receiver = c.held.carrier ∧ c.named.getD (c.held.key,c.held.stake) = (c.held.key,c.held.stake)
  then .ok c.held else .error ()

-- spec: perm.charter fn.contract.determined
theorem inspected (c : Call) (a : Argument) : inspect c = .ok a ↔ Valid c a := by
  rcases c with ⟨receiver,_|key,held⟩ <;>
    simp only [inspect,Valid,guard_success,Except.ok.injEq]
  · exact ⟨fun ⟨⟨h,_⟩,eq⟩ => by subst a; exact ⟨rfl,h,by simp⟩,
      fun ⟨eq,h,_⟩ => by subst a; exact ⟨⟨h,rfl⟩,rfl⟩⟩
  · exact ⟨fun ⟨⟨h,k⟩,eq⟩ => by subst a; exact ⟨rfl,h,by rintro p ⟨⟩; exact k⟩,
      fun ⟨eq,h,all⟩ => by subst a; exact ⟨⟨h,all _ rfl⟩,rfl⟩⟩

-- spec: perm.charter fn.contract.determined
def stage := Stage.ofDecision inspect Valid inspected

-- spec: perm.charter fn.contract.determined
theorem inferred (a : Argument) : stage.check ⟨a.carrier,none,a⟩ = .ok a :=
  (Stage.accepts ..).mpr ⟨rfl,rfl,by simp⟩

-- spec: perm.charter fn.contract.determined
theorem mismatch (a : Argument) (h : key ≠ a.key) :
    stage.check ⟨a.carrier,some (key,e),a⟩ = .error () := by
  rw [Stage.errors]
  rintro ⟨_,rfl,_,all⟩
  exact h (congrArg Prod.fst (all _ rfl))

-- spec: perm.charter fn.contract.determined
theorem changed_stake (a : Argument) (h : e ≠ a.stake) :
    stage.check ⟨a.carrier,some (a.key,e),a⟩ = .error () := by
  rw [Stage.errors]
  rintro ⟨_,rfl,_,all⟩
  exact h (congrArg Prod.snd (all _ rfl))

-- spec: perm.charter
theorem other (a : Argument) (h : c ≠ a.carrier) :
    stage.check ⟨c,k,a⟩ = .error () := by
  rw [Stage.errors]
  rintro ⟨_,rfl,bad,_⟩
  exact h bad

variable {R : Type} [Charter R]

-- spec: perm.charter perm.rules perm.asset
theorem preserved (s : State R) (h : Safe s) (v : R) (ok : valid v)
    (before : (s.pool k)[i]? = some w) :
    Permitted (issue s v) (.validate ⟨k,i⟩) ⟨issue s v,.validated w⟩ ∧ valid w := by
  have diff := Nat.ne_of_lt (issued h.1 before)
  exact StakeHistory.inspect ((created h _).mpr ok)
    (by simpa only [issue,Ledger.set,ite_eq_right diff] using before)

-- spec: perm.charter fn.contract.determined perm.rules perm.asset
theorem spare (s : State R) (safe : Safe s) (tag version : Nat) :
    let v := (empty : R)
    let first := issue s v
    let second := issue first v
    let p : Ref := ⟨s.next,0⟩
    let a : Argument := ⟨tag,s.next,version⟩
    Permitted s (.create v) ⟨first,.created s.next v⟩ ∧
    Permitted first (.validate p) ⟨first,.validated v⟩ ∧
    Permitted first (.create v) ⟨second,.created first.next v⟩ ∧
    Permitted second (.validate p) ⟨second,.validated v⟩ ∧
    stage.check ⟨tag,none,a⟩ = .ok a ∧
    stage.check ⟨tag,some (first.next,version),a⟩ = .error () := by
  have both := StakeRename.twice s (empty : R) valid_empty
  have one := (created safe _).mpr valid_empty
  have eq : ((issue s (empty : R)).pool s.next)[0]? = some empty := by
    simp only [issue,Ledger.set,ite_true]
    rfl
  exact ⟨both.1,(StakeHistory.inspect one eq).1,both.2.1,
    (preserved _ one _ valid_empty eq).1,inferred ⟨tag,s.next,version⟩,
    mismatch ⟨tag,s.next,version⟩ both.2.2.symm⟩

end Reference.Validity.CharterReader
