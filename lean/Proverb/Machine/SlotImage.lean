import Proverb.CoreSpec.RepresentationImage
import Proverb.Machine.HeapOps

/-!
The machine argument for partial.slot.convert. Transport's endpoints
are records. Here the active alternative carries one intact leaf, even
when the leaf is linear, private or has no bytes.
-/
namespace Proverb.Machine.SlotImage
open Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.Protection Charter

variable {S : Setting} {D : Type} {t u : S.Vs.Ty}

/-- The translation of a union with one payload and no stored tag. -/
structure Translation (S : Setting) (t u : S.Vs.Ty) where
  /-- partial.slot gives Init its single field, recoverable by matching. -/
  init : S.Vs.V → S.Vs.V
  injective : Function.Injective init
  /-- mach.value puts the choice in the ghost record of the value. -/
  tag : S.Vs.G → S.Vs.G
  ghost : ∀ x, S.Vs.ghost (init x) = tag (S.Vs.ghost x)
  /-- partial.slot.layout reads the active field at zero with its own decoder. -/
  decode : ∀ (bs : List AByte) g, bs.length = S.Vs.size u → S.Vs.decode u bs (tag g) =
    (S.Vs.decode t ((bs.drop 0).take (S.Vs.size t)) g).map init
  /-- reprchange.parts counts only the active payload. -/
  stake : ∀ g, S.gst (tag g) = S.gst g

structure Leaf (S : Setting) (D : Type) where
  ty : S.Vs.Ty
  val : S.Vs.V
  parts : List (Nat × Occurrence S D)
  accounts : S.gst (S.Vs.ghost val) = big parts (fun p => p.2.stakes)

variable {x y z : Leaf S D}

def Leaf.admits (x : Leaf S D) (bs : List AByte) :=
  S.Vs.decode x.ty bs (S.Vs.ghost x.val) = some x.val

/-- reprchange.image quantifies over all images of this extent. -/
structure Move (x y : Leaf S D) : Prop where
  typed : S.Vs.hasTy x.val x.ty
  size : S.Vs.size x.ty = S.Vs.size y.ty
  align : S.Vs.align x.ty = S.Vs.align y.ty
  accepts : ∀ bs, bs.length = S.Vs.size x.ty → x.admits bs → y.admits bs
  parts : x.parts = y.parts

theorem Move.read (h : Move x y) : y.admits (S.Vs.encode x.val) :=
  h.accepts _ (S.Vs.encode_len _ _ h.typed) (S.Vs.roundtrip _ _ h.typed)

theorem Move.target (h : Move x y) : S.Vs.hasTy y.val y.ty :=
  S.Vs.decode_ty _ _ _ _ h.read

theorem Move.unique (h : Move x y) (k : Move x z) (ty : y.ty = z.ty)
    (ghost : S.Vs.ghost y.val = S.Vs.ghost z.val) : y.val = z.val := by
  have r := h.read
  unfold Leaf.admits at r
  rw [ty, ghost] at r
  exact Option.some.inj (r.symm.trans k.read)

theorem Move.holdings (h : Move x y) :
    S.gst (S.Vs.ghost x.val) = S.gst (S.Vs.ghost y.val) := by
  rw [x.accounts, y.accounts, h.parts]

theorem Move.consume (h : Move x y) (mem : Mem S.Vs) (frame : Holding S.F)
    (inv : Inv S ⟨mem, join (S.gst (S.Vs.ghost x.val)) frame⟩) :
    S.Vs.hasTy y.val y.ty ∧ Inv S ⟨mem, join (S.gst (S.Vs.ghost y.val)) frame⟩ ∧
    x.parts.map (fun p => p.2.duties) = y.parts.map (fun p => p.2.duties) := by
  rw [← h.holdings, h.parts]
  exact ⟨h.target, inv, rfl⟩

def payload (t : S.Vs.Ty) (q : Occurrence S D) : Leaf S D :=
  ⟨t, q.value, [(0,q)], by simp [big_cons, Occurrence.stakes, unit]⟩

def filled (r : Translation S t u) (q : Occurrence S D) : Leaf S D :=
  ⟨u, r.init q.value, [(Storage.alignUp 0 (S.Vs.align t),q)], by
    simp [r.ghost, r.stake, big_cons, Occurrence.stakes, unit]⟩

theorem offset (S : Setting) (t : S.Vs.Ty) : Storage.alignUp 0 (S.Vs.align t) = 0 := by
  have pos := S.Vs.align_pos t
  simp [Storage.alignUp, Nat.div_eq_of_lt (show S.Vs.align t - 1 < S.Vs.align t by omega)]

/-- At the payload offset, a read covers the whole image, including padding. -/
theorem covers (size : S.Vs.size u = S.Vs.size t) (bs : List AByte)
    (len : bs.length = S.Vs.size u) :
    (bs.drop (Storage.alignUp 0 (S.Vs.align t))).take (S.Vs.size t) = bs := by
  rw [offset, List.drop_zero, ← size, ← len, List.take_length]

theorem both (r : Translation S t u) (q : Occurrence S D)
    (typed : S.Vs.hasTy q.value t) (size : S.Vs.size u = S.Vs.size t)
    (align : S.Vs.align u = S.Vs.align t) :
    Move (filled r q) (payload t q) ∧ Move (payload t q) (filled r q) := by
  have parts : (filled r q).parts = (payload t q).parts := by
    simp [filled, payload, offset]
  have reads (bs : List AByte) (len : bs.length = S.Vs.size t) :
      (filled r q).admits bs ↔ (payload t q).admits bs := by
    -- The target ghost comes from Init(x), even for an empty byte list.
    have whole := covers (S := S) (u := u) (t := t) size bs (len.trans size.symm)
    rw [offset] at whole
    simp only [Leaf.admits, filled, payload, r.ghost, r.decode bs _ (len.trans size.symm), whole]
    cases S.Vs.decode t bs (S.Vs.ghost q.value) <;> simp [r.injective.eq_iff]
  have back : Move (payload t q) (filled r q) :=
    ⟨typed, size.symm, align.symm, fun bs len => (reads bs len).mpr, parts.symm⟩
  exact ⟨⟨back.target, size, align, fun bs len => (reads bs (len.trans size)).mp, parts⟩, back⟩

def slot (a : CoreSpec.Kernel.Ty) : CoreSpec.Kernel.Ty := .named "std::heap::Slot" [a] [] []

/-- As in Endpoint, both layouts must fit and agree with the machine.
PR 1178 (CoreSpec/LayoutLemmas.lean) proves the symbolic equality with
Layout.Same and firstVariant.
Storage.bytesOf is partial. RepresentationTests checks it on concrete types. -/
theorem slot_image (P : CoreSpec.Kernel.Program)
    (lower : CoreSpec.Kernel.Ty → S.Vs.Ty) (a : CoreSpec.Kernel.Ty)
    (_fits : ∃ n, fitsAt P n a = true) (_slotFits : ∃ n, fitsAt P n (slot a) = true)
    (layout : Storage.bytesOf P a = .ok (S.Vs.size (lower a), S.Vs.align (lower a)))
    (slotLayout : Storage.bytesOf P (slot a) =
      .ok (S.Vs.size (lower (slot a)), S.Vs.align (lower (slot a))))
    (same : Storage.bytesOf P (slot a) = Storage.bytesOf P a)
    (r : Translation S (lower a) (lower (slot a))) (v : S.Vs.V)
    (typed : S.Vs.hasTy v (lower a)) (duties : List D) :
    let q : Occurrence S D := ⟨a,v,duties⟩
    Move (filled r q) (payload (lower a) q) ∧ Move (payload (lower a) q) (filled r q) := by
  rw [slotLayout, layout] at same
  injection same with pair
  exact both r _ typed (congrArg Prod.fst pair) (congrArg Prod.snd pair)

end Proverb.Machine.SlotImage

namespace Proverb.Machine.SlotImage.Examples
open Charter Proverb.CoreSpec.Kernel.Protection
noncomputable section

-- A byte, an owning pointer and unit. The number of Init constructors
-- belongs to the ghost record. Only the pointer owns a block token.
inductive Value where
  | byte (x : UInt8)
  | ptr (i : Nat)
  | unit

def bytes : Value → List AByte
  | .byte b => [.data b]
  | .ptr i => (List.range 8).map (.ptr ⟨i,0⟩ ·)
  | .unit => []

def block : Value → Option Nat
  | .ptr i => some i
  | _ => none

def read : List AByte → Option Nat → Option Value
  | [.data b], none => some (.byte b)
  | [], none => some .unit
  | bs, some i => if bs = bytes (.ptr i) then some (.ptr i) else none
  | _, _ => none

theorem read_bytes (v : Value) : read (bytes v) (block v) = some v := by
  cases v <;> simp [bytes, block, read]

theorem read_block {bs g v} (h : read bs g = some v) : block v = g ∧ (bytes v).length = bs.length := by
  unfold read at h
  split at h
  · cases h; exact ⟨rfl,rfl⟩
  · cases h; exact ⟨rfl,rfl⟩
  · split at h
    · cases h; subst_vars; exact ⟨rfl,rfl⟩
    · contradiction
  · contradiction

-- A type is the depth of wrapping and the byte width.
def values : Values where
  Ty := Nat × Nat
  V := Nat × Value
  G := Nat × Option Nat
  size := Prod.snd
  align t := if t.2 = 8 then 8 else 1
  hasTy v t := (v.1, (bytes v.2).length) = t
  encode v := bytes v.2
  ghost v := (v.1, block v.2)
  decode t bs g := if g.1 = t.1 ∧ bs.length = t.2 then
    (read bs g.2).map (Prod.mk g.1) else none
  copyable _ := False
  plain _ := none
  plain_copyable _ _ h := by cases h
  align_pos _ := by split <;> decide
  align_dvd_size t := by split <;> simp_all
  encode_len _ _ h := congrArg Prod.snd h
  roundtrip v t h := by subst t; simp [read_bytes]
  decode_ty t bs g v h := by
    split at h
    · rename_i ok
      obtain ⟨w,r,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Prod.ext ok.1 ((read_block r).2.trans ok.2)
    · contradiction
  decode_ghost t bs g v h := by
    split at h
    · obtain ⟨w,r,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Prod.ext rfl (read_block r).1
    · contradiction

def params : HeapParams values (fun _ => HStake values) where
  gst g := match g.2 with
    | none => empty
    | some i => Holding.single 0 (tokS (Vs := values) i 1 1)
  gst_copy _ h := False.elim h
  Cs := heapCorpSucc

abbrev S := heapSetting params

def instanceAt (n : Nat) : Translation S (0,n) (1,n) where
  init v := (v.1+1,v.2)
  injective := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (a+1,b) = (c+1,d) at h
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  tag g := (g.1+1,g.2)
  ghost _ := rfl
  stake _ := rfl
  decode bs g len := by
    change bs.length = n at len
    change (if g.1 + 1 = 1 ∧ bs.length = n then
      (read bs g.2).map (Prod.mk (g.1 + 1)) else none) = _
    subst n
    simp [S, heapSetting, values]
    split <;> cases read bs g.2 <;> rfl

def sample (v : Value) (a : CoreSpec.Kernel.Ty) : Occurrence S Nat :=
  ⟨a,(0,v),[7]⟩

theorem example_move (v : Value) (a : CoreSpec.Kernel.Ty) :
    let n := (bytes v).length
    let q := sample v a
    Move (filled (instanceAt n) q) (payload (0,n) q) ∧
    Move (payload (0,n) q) (filled (instanceAt n) q) :=
  both _ _ rfl rfl rfl

example := example_move (.byte 42) (.int 8 false false)
example := example_move (.ptr 5) (.ptr .bool)
example := example_move .unit (.tuple [] [])

theorem pointer_owns : S.gst (S.Vs.ghost (0,Value.ptr 5)) ≠ empty := by
  intro h
  have eq := congrArg (fun p : Holding S.F => (p 0).blk 5) h
  change (Holding.single (F := S.F) 0 (tokS (Vs := values) 5 1 1) 0).blk 5 =
    (empty : HStake values).blk 5 at eq
  change BlkPart.tok 1 1 false = BlkPart.none at eq
  contradiction

-- partial.slot gives Uninit empty holdings. This rules out a move by
-- holdings alone only when the payload owns something, as this pointer does.
theorem uninit_fails (x : Leaf S Nat) (uninit : S.gst (S.Vs.ghost x.val) = empty) :
    ¬ Move x (payload (0,8) (sample (.ptr 5) (.ptr .bool))) :=
  fun h => pointer_owns (h.holdings.symm.trans uninit)

-- Uninit may leave the byte unwritten. A byte owns nothing, but its
-- decoder rejects that image for every possible payload.
theorem unwritten_byte (b : UInt8) :
    let x := payload (0,1) (sample (.byte b) (.int 8 false false))
    S.gst (S.Vs.ghost x.val) = empty ∧
    S.Vs.decode x.ty [.uninit] (S.Vs.ghost x.val) = none ∧
    ¬ x.admits [.uninit] := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  change none = some ((0, Value.byte b) : Nat × Value) at h
  cases h

end
end Proverb.Machine.SlotImage.Examples
