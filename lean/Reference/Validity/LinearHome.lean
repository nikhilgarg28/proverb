import Reference.Validity.Stage

/-! Obligation projection of an owned place. A token identifies one
occurrence, even when a value has neither bytes nor permissions. The
field labels may carry the complete types and snapshots supplied at
opening. The list for a field includes everything it owns recursively.
A transfer result is a new home. The old place is then moved out. -/
namespace Reference.Validity.LinearHome

-- spec: core.ghost.linear types.zero-size
inductive Kind where
  | moveOnly | linear
  deriving DecidableEq

-- spec: core.ghost.linear types.zero-size
inductive Token where
  | duty (kind : Kind) (id : Nat)
  | permission (id : Nat)
  deriving DecidableEq

-- spec: core.ghost.linear core.check.destruct
abbrev Parent := Option (Kind × Nat)

-- spec: core.ghost.linear core.check.destruct
def tickets : Parent → List Token
  | none => []
  | some (kind,id) => [.duty kind id]

-- spec: core.ghost.linear core.check.destruct types.zero-size
structure Bundle (F : Type) where
  parent : Parent
  fields : List (F × List Token)

-- spec: core.ghost.linear core.check.destruct
inductive Place (F : Type) where
  | moved
  | whole (v : Bundle F)
  | opened (v : Bundle F)

variable {F : Type}

-- spec: core.ghost.linear types.zero-size core.check.destruct
def held : Place F → List Token
  | .moved => []
  | .whole b | .opened b => tickets b.parent ++ b.fields.flatMap Prod.snd

-- spec: core.check.destruct values.open.owned
structure Access where
  owned : Bool
  isStruct : Bool
  mayTakeApart : Bool

-- spec: core.check.destruct
def CanOpen (a : Access) := a.owned = true ∧ a.isStruct = true ∧ a.mayTakeApart = true

-- spec: core.check.destruct core.ghost.linear
def destruct (a : Access) : Place F → Except Unit (Place F)
  | .whole v =>
    if a.owned && a.isStruct && a.mayTakeApart then .ok (.opened {v with parent := none})
    else .error ()
  | _ => .error ()

-- spec: core.check.destruct core.ghost.linear
def Opens (a : Access) (p out : Place F) :=
  CanOpen a ∧ ∃ b, p = .whole b ∧ out = .opened ⟨none,b.fields⟩

-- spec: core.check.destruct core.ghost.linear values.open.owned
theorem destroyed (a : Access) (p out : Place F) :
    destruct a p = .ok out ↔ Opens a p out := by
  cases p <;> simp [destruct,Opens,CanOpen,and_assoc]
  split
  · rename_i h; exact ⟨fun ok => ⟨h.1,h.2.1,h.2.2,(Except.ok.inj ok).symm⟩,
      fun ok => congrArg Except.ok ok.2.2.2.symm⟩
  · rename_i bad; exact iff_of_false (by intro h; cases h)
      (fun h => bad ⟨h.1,h.2.1,h.2.2.1⟩)

-- spec: core.check.destruct core.ghost.linear
def stage (F : Type) (a : Access) : Stage (Place F) (Place F) Unit :=
  Stage.ofDecision (destruct a) (Opens a) (destroyed a)

-- spec: core.check.destruct core.ghost.linear values.open.owned
def unpack (v : Bundle F) := Place.opened v

-- spec: core.check.destruct core.ghost.linear values.open.owned types.zero-size
theorem retains (v : Bundle F) (a : Access) (out : Place F)
    (ok : destruct a (.whole v) = .ok out) :
    unpack v = .opened v ∧ held (unpack v) = held (.whole v) ∧
    out = .opened ⟨none,v.fields⟩ ∧
    held (.whole v) = tickets v.parent ++ held out := by
  obtain ⟨_,b,eq,rfl⟩ := (destroyed ..).mp ok
  cases eq
  exact ⟨rfl,rfl,rfl,rfl⟩

-- spec: core.ghost.linear types.zero-size
def move : Place F → Except Unit (Place F × Bundle F)
  | .whole v => .ok (.moved,v)
  | _ => .error ()

-- spec: core.ghost.linear types.zero-size values.open.owned
theorem moved (p : Place F) (out : Place F × Bundle F) :
    move p = .ok out ↔ p = .whole out.2 ∧ out.1 = .moved := by
  cases p <;> cases out <;> simp [move,eq_comm,and_comm]

-- spec: core.ghost.linear types.zero-size
def transfer (F : Type) : Stage (Place F) (Place F × Bundle F) Unit :=
  Stage.ofDecision move (fun p out => p = .whole out.2 ∧ out.1 = .moved) moved

-- spec: core.ghost.linear types.zero-size
theorem once (p : Place F) (out : Place F × Bundle F) (yes : move p = .ok out) :
    held p = held (.whole out.2) ∧ held out.1 = [] ∧ move out.1 = .error () := by
  obtain ⟨rfl,eq⟩ := (moved ..).mp yes
  rw [eq]; exact ⟨rfl,rfl,rfl⟩

/- Snapshot and storage data have no owner slot. Only the checked
place projection can supply a bundle. -/
-- spec: core.ghost.linear
def fromStore {A B : Type} (p : Place F) (_snapshot : A) (_storage : B) := move p

-- spec: core.ghost.linear types.zero-size
theorem stale {A B : Type} (snapshot : A) (storage : B) :
    fromStore (F := F) .moved snapshot storage = .error () := rfl

-- spec: core.check.destruct core.ghost.linear
def reassemble (parent : Parent) (fields : List (F × List Token)) :=
  Place.whole (F := F) ⟨parent,fields⟩

-- spec: core.check.destruct core.ghost.linear
theorem restored (a : Access) (v : Bundle F) (out : Place F)
    (ok : destruct a (.whole v) = .ok out) (kind : Kind) (fresh : Nat) :
    held (reassemble (some (kind,fresh)) v.fields) = .duty kind fresh :: held out := by
  rw [(retains v a out ok).2.2.1]
  rfl

end Reference.Validity.LinearHome
