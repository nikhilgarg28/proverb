import Reference.Validity.YieldPublish
import Reference.Validity.YieldMixed
import Reference.Validity.DropGeneric

/-! Concrete receipt and release observations. The first-element
example holds onto the original tail. The caller's final write is
the value used for the parent, regardless of intermediate writes. -/
namespace Reference.Validity.YieldReceipts
open YieldBase YieldOrigin YieldPass YieldEnd

-- spec: values.alias.result fn.accessor.final core.check.release
def returned (n : Nat) (rest : List Nat) : Source (List Nat) :=
  ⟨.alias .exclusive (.call .exclusive [(.exclusive,.direct (.parameter 0 .write))]),rest,n⟩

-- spec: values.alias.result fn.accessor.final core.check.release
def update : Stage (List Nat × Nat) (List Nat) Unit where
  valid p xs := xs = p.2 :: p.1
  rejects _ _ := False
  check p := .ok (p.2 :: p.1)
  accepts _ _ := by rw [Except.ok.injEq,eq_comm]
  errors _ _ := by simp

-- spec: values.alias.result fn.accessor.final core.check.release
theorem last (old : Nat) (rest writes : List Nat) (n : Nat) :
    (pipeline update .exclusive (writes ++ [n])).check (returned old rest) =
      .ok ⟨old,n,n :: rest⟩ :=
  latest _ _ _ _ _ ((permitted ..).mp rfl) rfl

-- spec: values.alias.result fn.accessor.final core.check.release
theorem first (old : Nat) (tail : List Nat) :
    (pipeline update .exclusive [7]).check (returned old tail) =
      .ok ⟨old,7,(old :: tail).set 0 7⟩ :=
  last old tail [] 7

-- spec: values.alias.result fn.accessor.origin fn.accessor.yield
theorem option (n : Nat) :
    let slot := Expr.part (.direct (.parameter 0 .read)) (.field 0)
    let e := Expr.alias .shared (.call .shared [(.shared,slot)])
    (pipeline update .shared []).check ⟨e,[],n⟩ = .ok ⟨n,n,[n]⟩ ∧
    (pipeline update .shared [0]).check ⟨e,[],n⟩ = .error (.inl (.inr ())) := by
  exact ⟨rfl,rfl⟩

-- spec: values.alias.result fn.accessor.final core.check.accessor.pass
theorem nested (old : Nat) :
    let u := start .exclusive (returned old [])
    let v := {u with current := 17}
    (YieldWrites.stage [17] (List Nat)).check u = .ok v ∧
    (YieldPass.stage (Live (List Nat)) .exclusive).check (forward v) =
      .ok (start .exclusive (forward v)) ∧
    (start .exclusive (forward v)).entry.content = 17 ∧
    (start .exclusive (forward v)).entry.hold.entry.content = old := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- spec: fn.accessor.final fn.accessor.yield
theorem inserted :
    (pipeline update .exclusive [42]).check (returned 7 []) = .ok ⟨7,42,[42]⟩ :=
  last 7 [] [] 42

-- spec: fn.accessor.final core.check.release
theorem ignored {V S : Type} (invoke : CoreDrop.Invoke V S)
    (env : Option DropStatus.Contract → S) (v : V) (k : Nat) :
    ¬ DropGeneric.Uniform invoke env v k ⟨true,.unrestricted⟩ (.lose .ignore) := by
  intro h
  obtain ⟨d,e⟩ := (DropGeneric.unbounded ..).mp h
  cases e

-- spec: fn.accessor.final core.check.release
theorem wrong_input {V S : Type} (invoke : CoreDrop.Invoke V S)
    (env : Option DropStatus.Contract → S) (v : V) (k : Nat) :
    ¬ DropGeneric.Uniform invoke env v k ⟨true,.unrestricted⟩ (.lose .ignore) ∧
    (pipeline update .exclusive [42]).check (returned 7 []) ≠ .ok ⟨7,42,[7]⟩ :=
  ⟨ignored invoke env v k,by rw [inserted]; simp⟩

-- spec: fn.accessor.final core.check.release
theorem old_slot {V S : Type} (invoke : CoreDrop.Invoke V S)
    (env : Option DropStatus.Contract → S) (v : V) (k : Nat) :
    ¬ DropGeneric.Uniform invoke env v k ⟨true,.unrestricted⟩ (.lose .ignore) ∧
    (some 3 : Option Nat) ≠ none ∧
    (pipeline update .exclusive [42]).check (returned 7 []) = .ok ⟨7,42,[42]⟩ :=
  ⟨ignored invoke env v k,by decide,inserted⟩

end Reference.Validity.YieldReceipts
