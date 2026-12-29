import Reference.Validity.PayloadEffects

/-! The enclosing obligation check is one premise of scope exit.
Other checks include holds, field contents, and open Drop types.
A successful guard alone does not authorize ending an arbitrary place. -/
namespace Reference.Validity.EmptyTicket
open LinearHome

variable {F : Type}

-- spec: types.zero-size core.ghost.linear values.open.owned core.check.end
def outstanding : Place F → Parent
  | .moved => none
  | .whole b | .opened b => b.parent

-- spec: types.zero-size core.ghost.linear values.open.owned core.check.end
def finish (p : Place F) : Except Unit (Place F) :=
  match outstanding p with
  | some (.linear,_) => .error ()
  | _ => .ok p

-- spec: types.zero-size core.ghost.linear values.open.owned core.check.end
theorem finished (p out : Place F) :
    finish p = .ok out ↔ (∀ k, outstanding p ≠ some (.linear,k)) ∧ p = out := by
  unfold finish
  cases outstanding p with
  | none => simp
  | some v => rcases v with ⟨k,n⟩; cases k <;> simp

-- spec: core.check.end core.ghost.linear
def stage (F : Type) : Stage (Place F) (Place F) Unit :=
  Stage.ofDecision finish (fun p out => (∀ k, outstanding p ≠ some (.linear,k)) ∧ p = out)
    finished

-- spec: core.check.end core.ghost.linear values.open.owned core.check.destruct
theorem linear (k : Nat) (fs : List (F × List Token)) :
    let b : Bundle F := ⟨some (.linear,k),fs⟩
    finish (.whole b) = .error () ∧ finish (unpack b) = .error () ∧
    finish (reassemble (some (.linear,k)) fs) = .error () := ⟨rfl,rfl,rfl⟩

-- spec: types.zero-size core.ghost.linear
def ticket (id : Nat) : Bundle Unit := ⟨some (.linear,id),[]⟩

-- spec: types.zero-size core.ghost.linear core.check.destruct
def visible : Access := ⟨true,true,true⟩

-- spec: types.zero-size core.ghost.linear core.check.destruct values.open.owned
theorem redeem (k : Nat) :
    let v := ticket k
    let out := Place.opened (F := Unit) ⟨none,[]⟩
    (LinearHome.stage Unit visible).check (.whole v) = .ok out ∧
      finish out = .ok out ∧ held out = [] ∧
      HomeHistory.Change ⟨held (.whole v),[]⟩ ⟨[],[.duty .linear k]⟩ :=
  ⟨rfl,rfl,rfl,.finish (some (.linear,k))⟩

-- spec: types.zero-size core.ghost.linear core.check.end values.open.owned
theorem lost (k : Nat) (n : Nat) :
    let b := ticket k
    (EmptyLayout.aggregate []).bytes = 0 ∧
    PayloadEffects.emit n [] (.whole b) = [] ∧ held (.whole b) = [.duty .linear k] ∧
    finish (.whole b) = .error () ∧ finish (unpack b) = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.ghost.linear types.zero-size
theorem twice (k : Nat) (data : List UInt8) :
    let t := ticket k
    move (.whole t) = .ok (.moved,t) ∧
    fromStore (F := Unit) .moved t data = .error () :=
  ⟨rfl,rfl⟩

-- spec: core.ghost.linear core.check.destruct types.zero-size
theorem envelope (x y : Nat) (different : x ≠ y) :
    let token := Token.duty .linear x
    let envelope := reassemble (F := Unit) (some (.linear,y)) [((),[token])]
    let delivered : Bundle Unit := ⟨some (.linear,y),[((),[token])]⟩
    move envelope = .ok (.moved,delivered) ∧
      held envelope = [.duty .linear y,token] ∧ (held envelope).Nodup ∧
      ∃ out, destruct visible (.whole delivered) = .ok out ∧ held out = [token] := by
  refine ⟨rfl,rfl,?_,.opened ⟨none,[((),[.duty .linear x])]⟩,rfl,rfl⟩
  simp [held,reassemble,tickets,Ne.symm different]

-- spec: core.check.destruct core.ghost.linear types.zero-size
theorem permission (k id : Nat) :
    let b : Bundle Unit := ⟨some (.linear,k),[((),[.permission id])]⟩
    let out : Place Unit := .opened ⟨none,b.fields⟩
    (EmptyLayout.aggregate [none]).bytes = 0 ∧
      destruct visible (.whole b) = .ok out ∧ held out = [.permission id] ∧
      destruct {visible with mayTakeApart := false} (.whole b) = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.EmptyTicket
