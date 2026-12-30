import Proverb.Machine.HeapOps
open Proverb.Machine Proverb.Machine.Charter Classical
namespace Registry
noncomputable section

-- C-lite. Only the semantic interpretation contains a dependent package.
-- Children are directly held whole grants, never transitive closure.
inductive Record (Ticket : Type) : Type 1 where
  | mk (A : Type) (x : A) (children : List (Nat × AByte × Record Ticket)) (tickets : List Ticket)

variable {Ticket : Type}
def Record.tag : Record Ticket → Type
  | .mk A _ _ _ => A

def Record.links : Record Ticket → List (Nat × AByte × Record Ticket)
  | .mk _ _ l _ => l

def Record.tickets : Record Ticket → List Ticket
  | .mk _ _ _ ts => ts

abbrev Value (Ticket : Type) := AByte × Record Ticket
def decode (A : Type) (bs : List AByte) (g : Record Ticket) : Option (Value Ticket) :=
  match bs with
  | [b] => if g.tag = A then some (b,g) else none
  | _ => none

-- One runtime byte per slot. Restrict copy conservatively to no children.
abbrev vs (Ticket : Type) : Values where
  Ty := Type
  V := Value Ticket
  G := Record Ticket
  tyEq := Classical.typeDecidableEq _
  size _ := 1
  align _ := 1
  hasTy v t := v.2.tag = t
  encode v := [v.1]
  ghost := Prod.snd
  decode := decode
  copyable g := g.links = [] ∧ g.tickets = []
  plain _ := none
  plain_copyable _ _ h := by contradiction
  align_pos _ := by decide
  align_dvd_size _ := by decide
  encode_len _ _ _ := rfl
  roundtrip v t h := by simp [decode, h]
  decode_ty t bs g v h := by
    unfold decode at h
    split at h <;> simp_all
    obtain ⟨ht, rfl⟩ := h
    exact ht
  decode_ghost t bs g v h := by
    unfold decode at h
    split at h <;> simp_all
    obtain ⟨_, rfl⟩ := h
    rfl

abbrev family (T : Type) (R : Nat → Type 1) [∀ n, Charter (R n)] :=
  heapFamily (vs T) R

-- The bridge accepts any family of lawful user Corps and a small
-- permission language. Its interpretation may distribute to several tags.
def link {T : Type} {R : Nat → Type 1} [∀ n, Charter (R n)]
    (own : Nat × Value T → HStake (vs T))
    (claims : T → Holding (family T R))
    (corps : ∀ n, Corp (vs T) (family T R) (n+1)) : HeapParams (vs T) R where
  gst g := join (Holding.single 0 (big (Record.links g) own))
                (big (Record.tickets g) claims)
  gst_copy g h := by
    obtain ⟨hl,ht⟩ := h
    change Record.links g = [] at hl
    change Record.tickets g = [] at ht
    rw [hl,ht]
    change join (Holding.single (F := family T R) 0 empty) empty = empty
    have zero (i : Nat) : Holding.single (F := family T R) i empty = empty := by
      funext j
      by_cases e : i = j
      · subst j; simp
      · simp [Holding.single_ne _ e]
    rw [zero,unit]
  Cs := corps

end
end Registry
