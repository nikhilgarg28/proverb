import Bridge
open Proverb.Machine Proverb.Machine.Charter Classical
namespace Twin
noncomputable section

structure Ticket where
  left : Nat
  right : Nat
  bit : Bool

abbrev Record := Registry.Record Ticket
abbrev Value := Registry.Value Ticket
abbrev vs := Registry.vs Ticket

structure Desc (A : Type) where
  byte : A → AByte
  children : A → List (Nat × Value)
  tickets : A → List Ticket

variable {A B : Type}

def pack (d : Desc A) (x : A) : Value :=
  (d.byte x, .mk A x (d.children x) (d.tickets x))

theorem pack_inj (d : Desc A) {x y : A} (h : pack d x = pack d y) : x = y := by
  unfold pack at h
  injection h with _ hg
  cases hg
  rfl

def stored (d : Desc A) (i : Nat) (f : PFrac) (x : A) : HStake vs :=
  cellS (Vs := vs) A (cellLoc i) f (some (pack d x))

def own (p : Nat × Value) : HStake vs :=
  join (cellS (Vs := vs) p.2.2.tag (cellLoc p.1) PFrac.one (some p.2))
       (tokS p.1 1 1)

def primary : Desc Bool := ⟨fun b => .data (if b then 1 else 0), fun _ => [], fun _ => []⟩
def backup : Desc UInt8 := ⟨.data, fun _ => [], fun _ => []⟩
def code (b : Bool) : UInt8 := if b then 85 else 170

def pairAt (i j : Nat) (b : Bool) (y : UInt8) : HStake vs :=
  join (stored primary i PFrac.one b) (stored backup j PFrac.one y)

def image (t : Ticket) := pairAt t.left t.right t.bit (code t.bit)

-- A sealed ledger is generated only by matched heterogeneous pairs.
-- No inverse that splits the protected half of a pair is exported.
inductive Matched : HStake vs → Prop
  | nil : Matched empty
  | pair (p : Ticket) : Matched (image p)
  | both {x y} : Matched x → Matched y → Matched (join x y)

structure Stake where
  editing : HStake vs
  sealedPart : HStake vs
  certified : Matched sealedPart

def total (x : Stake) := join x.editing x.sealedPart
def edit (x : HStake vs) : Stake := ⟨x,empty,.nil⟩
def closedClaim (p : Ticket) : Stake := ⟨empty,image p,.pair p⟩

instance : Charter Stake where
  join x y := ⟨join x.editing y.editing,join x.sealedPart y.sealedPart,
    .both x.certified y.certified⟩
  empty := edit empty
  valid x := valid (total x)
  comm x y := by simp only [comm x.editing, comm x.sealedPart]
  assoc x y z := by simp only [assoc]
  unit x := by simp [edit,unit]
  valid_part x y h := by
    apply valid_part (total x) (total y)
    unfold total at *
    have e : join (join x.editing y.editing) (join x.sealedPart y.sealedPart) = join (join x.editing x.sealedPart) (join y.editing y.sealedPart) := by ac_rfl
    rw [← e]; exact h
  valid_empty := by simp [total,edit,unit,valid_empty]

@[simp] theorem total_edit (x) : total (edit x) = x := unit _
@[simp] theorem total_seal (p) : total (closedClaim p) = image p := unit_left _
@[simp] theorem total_join (x y) : total (join x y) = join (total x) (total y) := by
  change join (join x.editing y.editing) (join x.sealedPart y.sealedPart) = _
  unfold total
  ac_rfl

abbrev R := fun _ : Nat => Stake
abbrev F := heapFamily vs R
def books (v : View vs) (x : Stake) := hbooks v (total x)

def replica (n : Nat) : Corp vs F (n+1) where
  books := books
  born a k l := edit (hborn a k l)
  books_empty := by
    change hbooks _ (total (edit empty))
    rw [total_edit]
    exact (heapCorp (Vs := vs) R).books_empty
  books_valid _ _ h := h.1
  books_drop v x y h := by
    change hbooks v (total (join x y)) at h
    erw [total_join] at h
    exact hbooks_drop _ _ _ h
  born_ok v x i k l h hi := by
    change hbooks _ (total (join x (edit _)))
    erw [total_join,total_edit]
    exact hborn_ok _ _ _ _ _ _ h hi
  retire_ok v x i k l h := by
    change hbooks v (total (join x (edit _))) at h
    erw [total_join,total_edit] at h
    exact hretire_ok _ _ _ _ _ h
  born_live v x i k l h := by
    change hbooks v (total (join x (edit _))) at h
    erw [total_join,total_edit] at h
    obtain ⟨_,_,b,hb,_⟩ := hborn_parts h
    exact ⟨b,hb⟩

def params : HeapParams vs R :=
  Registry.link (R := R) own (fun p => Holding.single 1 (closedClaim p)) replica

abbrev machine := heapSetting params
abbrev Rights := Holding machine.F
def issued (s : Stake) : Rights := Holding.single 1 s

end
end Twin
