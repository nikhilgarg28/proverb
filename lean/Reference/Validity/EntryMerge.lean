import Reference.Validity.EntryTrace
import Reference.Validity.YieldPass

/-! The table enumerates the live holds of G, newest first. A group has one parent, frozen arguments, per-result names and modes, and a canonical identifier for the entire restoration obligation. The table omits current contents, which may become new variables at the join. Equality is extensional on these records. -/
namespace Reference.Validity.EntryMerge
open EntryMethod EntryStep YieldBase

-- spec: core.check.hold.exit
abbrev Place := Nat × SepPath.Path

-- spec: core.check.hold.exit
inductive Source where
  | place (path : Place)
  | accessor (fn : Nat) (args : List (Loan × Place)) (remainder : Nat)
  deriving DecidableEq

-- spec: core.check.hold.exit
structure Record where
  parent : Receiver
  origin : Source
  components : List Receiver
  call : Option (Pin × Bool)
  deriving DecidableEq

-- spec: core.check.hold.exit
abbrev Table := List Record

-- spec: core.check.hold.exit
def phase (h : Record) : Phase := match h.call with
  | none => .fresh
  | some (p,false) => .active p
  | some (p,true) => .exited p

-- spec: core.check.hold.exit
def Same (left right : Table) := ∀ h, h ∈ left ↔ h ∈ right

-- spec: core.check.hold.exit
def agrees (left right : Table) : Bool :=
  left.all (fun h => decide (h ∈ right)) && right.all (fun h => decide (h ∈ left))

-- spec: core.check.hold.exit
theorem same (left right : Table) : agrees left right = true ↔ Same left right := by
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨a,b⟩ h => ⟨a h,b h⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

-- spec: core.check.hold.exit
inductive Edge where
  | jump | continueLoop
  deriving DecidableEq

variable (anchor : Table)

-- spec: core.check.hold.exit
def Valid (incoming : List (Edge × Table)) (out : Table) :=
  (∀ x ∈ incoming, Same anchor x.2) ∧ out = anchor

-- spec: core.check.hold.exit
def merge (incoming : List (Edge × Table)) : Except Unit Table :=
  if incoming.all (fun x => agrees anchor x.2) then .ok anchor else .error ()

-- spec: core.check.hold.exit
theorem merged (incoming : List (Edge × Table)) (out : Table) :
    merge anchor incoming = .ok out ↔ Valid anchor incoming out := by
  simp only [merge,guard_success,List.all_eq_true,same,Except.ok.injEq,Valid,eq_comm (a := out)]

-- spec: core.check.hold.exit
def stage := Stage.ofDecision (merge anchor) (Valid anchor) (merged anchor)

variable {anchor}

-- spec: core.check.hold.exit
theorem across (h : Valid anchor incoming out) (i : x ∈ incoming) (j : y ∈ incoming) :
    Same x.2 y.2 ∧ Same x.2 out := by
  obtain ⟨ok,rfl⟩ := h
  exact ⟨fun a => (ok x i a).symm.trans (ok y j a),fun a => (ok x i a).symm⟩

-- spec: core.check.hold.exit
theorem invariant (h : Valid anchor incoming out) (i : x ∈ incoming) (m : a ∈ anchor) :
    a ∈ x.2 ∧ a ∈ out ∧
    ∀ paths, EntryTrace.Path e a.parent (phase a) paths (phase a) → paths = [] := by
  exact ⟨(h.1 x i a).mp m,h.2.symm ▸ m,fun _ => EntryTrace.acyclic⟩

-- spec: core.check.hold.exit
theorem fewer (m : a ∈ anchor) (gone : a ∉ xs) (edge : Edge) :
    (stage anchor).check [(edge,xs),(edge,xs)] = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok⟩
  exact gone ((ok.1 (edge,xs) (by simp) a).mp m)

-- spec: core.check.hold.exit
theorem pin_fixed (ok : Valid [a] [(edge,[b])] out) :
    a.parent = b.parent ∧ a.origin = b.origin ∧ a.components = b.components ∧
    phase a = phase b ∧ pins (phase a) = pins (phase b) := by
  have eq : a = b := List.mem_singleton.mp ((ok.1 (edge,[b]) (by simp) a).mp (by simp))
  subst b; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.EntryMerge
