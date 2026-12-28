import Reference.Validity.ContractColumns
import Reference.Validity.UnitOperand

/-! A specialized contract retains its public order. Route ordinary work
to the proof and permission judgments. Entries without parts still have
an operand. The position counts every entry, including proof entries. -/
namespace Reference.Validity.ContractRequest
open UnitOperand PermissionParts

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
inductive Kind where
  | proposition (goal : Nat)
  | permission (need : Need)

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
inductive Actual where
  | proof (term : Nat)
  | permission (a : Argument)

-- spec: fn.contract.explicit.named fn.contract.unit
abbrev Row := Kind × Option Actual

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
inductive Task where
  | proof (goal : Nat) (term : Option Nat)
  | permission (q : Need) (actual : Option Argument)
  | ready (o : Operand)

-- spec: fn.contract.unit perm.tuple.parts
def route (i : Nat) (q : Need) (a : Option Argument) : Except Unit Task :=
  if (parts q.type).isEmpty then (prepare i q a).map Task.ready
  else .ok (.permission q a)

-- spec: fn.contract.unit perm.tuple.parts
inductive Routes (i : Nat) (q : Need) (a : Option Argument) : Task → Prop where
  | ready : Empty q.type → Checks i q a o → Routes i q a (.ready o)
  | ordinary : ¬ Empty q.type → Routes i q a (.permission q a)

-- spec: fn.contract.unit perm.tuple.parts
theorem routed (i : Nat) (q : Need) (a : Option Argument) (t : Task) :
    route i q a = .ok t ↔ Routes i q a t := by
  have h : (parts q.type).isEmpty = true ↔ Empty q.type := by simp [← empty]
  constructor
  · rw [route]
    split
    · rename_i yes
      cases e : prepare i q a <;> intro ok <;> cases ok
      exact .ready (h.mp yes) ((prepared ..).mp e)
    · rename_i no
      intro eq; cases eq; exact .ordinary (no ∘ h.mpr)
  · intro ok
    cases ok with
    | ready emp ck => rw [route,ite_eq_left (h.mpr emp),(prepared ..).mpr ck]; rfl
    | ordinary no => rw [route,ite_eq_right (no ∘ h.mp)]

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
def send (i : Nat) : Row → Except Unit Task
  | (.proposition p,none) => .ok (.proof p none)
  | (.proposition p,some (.proof v)) => .ok (.proof p (some v))
  | (.permission q,none) => route i q none
  | (.permission q,some (.permission a)) => route i q (some a)
  | _ => .error ()

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
inductive Sends (i : Nat) : Row → Task → Prop where
  | proof : Sends i (.proposition p,a.map Actual.proof) (.proof p a)
  | permission : Routes i q a t → Sends i (.permission q,a.map Actual.permission) t

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
theorem sent (i : Nat) (r : Row) (t : Task) :
    send i r = .ok t ↔ Sends i r t := by
  constructor
  · rcases r with ⟨(_|_),(_|(_|_))⟩
    · intro h; cases h; exact .proof (a := none)
    · intro h; cases h; exact .proof (a := some _)
    · intro h; cases h
    · exact fun h => .permission (a := none) ((routed ..).mp h)
    · intro h; cases h
    · exact fun h => .permission (a := some _) ((routed ..).mp h)
  · intro h
    cases h with
    | @proof _ a => cases a <;> rfl
    | @permission _ a _ ok => cases a <;> exact (routed ..).mpr ok

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
def make : Nat → List Row → Except Unit (List Task)
  | _,[] => .ok []
  | i,x :: xs => do
    let t ← send i x
    let ts ← make (i+1) xs
    return t :: ts

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
inductive Requests : Nat → List Row → List Task → Prop where
  | done : Requests i [] []
  | next : Sends i r t → Requests (i+1) rs ts → Requests i (r :: rs) (t :: ts)

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
theorem made (i : Nat) (xs : List Row) (ys : List Task) :
    make i xs = .ok ys ↔ Requests i xs ys := by
  constructor
  · induction xs generalizing i ys with
    | nil => intro h; cases h; exact .done
    | cons x xs ih =>
      rw [make]
      cases h : send i x with
      | error => intro e; cases e
      | ok t =>
        cases k : make (i+1) xs <;> intro e <;> cases e
        exact .next ((sent ..).mp h) (ih _ _ k)
  · intro h
    induction h with
    | done => rfl
    | next ok _ ih => rw [make,(sent ..).mpr ok,ih]; rfl

-- spec: fn.contract.explicit.named fn.contract.unit fn.contract.discharge
def stage : Stage (List Row) (List Task) Unit :=
  Stage.ofDecision (make 0) (Requests 0) (made 0)

-- spec: fn.contract.unit
theorem positions (h : Requests i xs ys) : xs.length = ys.length := by
  induction h <;> simp_all

-- spec: fn.contract.unit
theorem origin (ok : Requests i xs ys) (n : Nat) (slot : ys[n]? = some t) :
    ∃ r, xs[n]? = some r ∧ Sends (i+n) r t := by
  induction ok generalizing n with
  | done => simp at slot
  | @next j r v rs vs head _ ih =>
    cases n with
    | zero => cases slot; exact ⟨_,rfl,head⟩
    | succ n =>
      obtain ⟨a,m,k⟩ := ih n slot
      rw [show j+n.succ = j+1+n by omega]
      exact ⟨a,m,k⟩

-- spec: fn.contract.unit
theorem local_id (ok : Requests 0 xs ys) (n : Nat)
    (slot : ys[n]? = some (.ready o)) (temp : localIndex o = some j) :
    j = n := by
  obtain ⟨_,_,s⟩ := origin ok n slot
  cases s with
  | permission r =>
    cases r with
    | ready _ ck => simpa using (fresh ck temp).1

-- spec: fn.contract.unit
theorem distinct (ok : Requests 0 xs ys) (a b : Nat) (ne : a ≠ b)
    (x : ys[a]? = some (.ready u)) (y : ys[b]? = some (.ready v))
    (one : localIndex u = some n) (two : localIndex v = some m) : n ≠ m := by
  rw [local_id ok a x one,local_id ok b y two]
  exact ne

end Reference.Validity.ContractRequest
