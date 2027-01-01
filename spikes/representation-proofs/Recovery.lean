import Owned

/- Recover the byte classes as ordinary propositions and laws. -/
namespace Repr
open Proverb.Machine
variable {R : Type} {a b : Code R}

abbrev Bytes (n : Nat) := {bs : List UInt8 // bs.length = n}
def asData {n : Nat} (v : Bytes n) := v.val.map AByte.data
def octets (n : Nat) : Code R := Code.scalar (Bytes n) n asData
  (fun x => by simp [asData,x.property]) (by
    intro x y h
    apply Subtype.ext
    let f : AByte → UInt8 := fun | .data v => v | _ => 0
    have left : f ∘ AByte.data = id := rfl
    have eq := congrArg (List.map f) h
    simpa only [asData,List.map_map,left,List.map_id] using eq)

def Encodes (a : Code R) (x : a.X) (bytes : Bytes a.n) :=
  a.mask x = (asData bytes).map some ∧ a.parts x = []

def Reads (a : Code R) (v : Bytes a.n) (x : a.X) :=
  Fits (a.mask x) (asData v) ∧ a.parts x = []
def Valid (a : Code R) (v : Bytes a.n) := ∃ x, Reads a v x
def IntoBytes (a : Code R) := ∀ x, ∃ v, Encodes a x v
def FromBytes (a : Code R) := ∀ v, Valid a v
def zeros (n : Nat) : Bytes n := ⟨List.replicate n 0,List.length_replicate⟩

theorem emit {x : a.X} {v : Bytes a.n} (h : Encodes a x v) :
    Maps a (octets a.n) x v :=
  ⟨by rw [h.1];exact fun _ k => k,h.2⟩

theorem parse {x : a.X} {v : Bytes a.n} (h : Reads a v x) :
    Maps (octets a.n) a v x := by
  refine ⟨?_,h.2.symm⟩
  intro m r
  have e := (concrete (asData v) m).mp r
  exact e ▸ h.1

theorem zeroed (h : Valid a (zeros a.n)) :
    ∃ x, Maps (octets a.n) a (zeros a.n) x := h.imp fun _ r => parse r

theorem viaBytes {x : a.X} {y : b.X} {source : Bytes a.n} {target : Bytes b.n}
    (h : Encodes a x source) (same : source.val = target.val) (r : Reads b target y) :
    Maps a b x y := by
  refine (emit h).trans (Maps.trans ?_ (parse r))
  constructor
  · change Covers ((source.val.map AByte.data).map some) ((target.val.map AByte.data).map some)
    rw [same];exact fun _ k => k
  · rfl

/-- Information-free reads require uniqueness. Existence alone does not
    pick a history. Explicit target witnesses need no such uniqueness. -/
def Determined (a : Code R) := ∀ v x y, Reads a v x → Reads a v y → x = y

theorem twoHistories :
    ¬ Determined (Code.byte.pair (Code.pureField (R := R) Nat)) := by
  intro h
  have e := h ⟨[7],rfl⟩ ((7 : UInt8),(0 : Nat)) ((7 : UInt8),(1 : Nat)) ⟨⟨.inr rfl,trivial⟩,rfl⟩ ⟨⟨.inr rfl,trivial⟩,rfl⟩
  have bad : (0 : Nat) = 1 := congrArg Prod.snd e
  cases bad

/-- For IntoBytes, an initialized read gives back the exact mask. -/
theorem exactRead (ha : IntoBytes a) {x : a.X} {v : Bytes a.n} (r : Reads a v x) :
    a.mask x = (asData v).map some := by
  obtain ⟨b,h,_⟩ := ha x
  have ok := r.1
  rw [h] at ok
  rw [h,(concrete _ _).mp ok]

/-- The usual mutable byte API is a lens on the subset of source values
    whose image is initially accepted by the target. -/
def compatible (a b : Code R) (x : a.X) :=
  ∃ y, a.mask x = b.mask y

noncomputable def byteLens (a b : Code R) (size : a.n = b.n)
    (emitA : IntoBytes a) (emitB : IntoBytes b) (any : FromBytes a)
    (da : Determined a) (db : Determined b) : Lens (a.refine (compatible a b)) b := by
  classical
  have unique {c : Code R} (emitC : IntoBytes c) (d : Determined c)
      (x y : c.X) (same : c.mask x = c.mask y) : x = y := by
    obtain ⟨v,h,free⟩ := emitC x
    exact d v x y ⟨by rw [h];exact (concrete _ _).mpr rfl,free⟩
      ⟨by rw [← same,h];exact (concrete _ _).mpr rfl,(emitC y).choose_spec.2⟩
  let get := fun x : {x : a.X // compatible a b x} => x.property.choose
  have eg : ∀ x : {x : a.X // compatible a b x}, a.mask x.val = b.mask (get x) :=
    fun x => x.property.choose_spec
  have restore : ∀ y : b.X, ∃ x : a.X, a.mask x = b.mask y := by
    intro y
    obtain ⟨v,hv,_⟩ := emitB y
    let u : Bytes a.n := ⟨v.val,v.property.trans size.symm⟩
    obtain ⟨x,hr⟩ := any u
    exact ⟨x,(exactRead emitA hr).trans hv.symm⟩
  let back := fun y : b.X =>
    (⟨(restore y).choose, y, (restore y).choose_spec⟩ : {x : a.X // compatible a b x})
  exact {
    get := get
    put := fun _ y => back y
    image := eg
    keeps := fun x => (emitA x.val).choose_spec.2.trans (emitB (get x)).choose_spec.2.symm
    unchanged := fun x => Subtype.ext (unique emitA da _ _
      ((restore (get x)).choose_spec.trans (eg x).symm))
    readback := fun _ y => unique emitB db _ _ ((eg (back y)).symm.trans (restore y).choose_spec)
    last := fun _ _ _ => rfl
  }

/-- The address is encoded in the storage. The erased cell index
    distinguishes same-address slots. Protect the *whole* Loc. -/
inductive Obligation where
  | lease (place : Loc) (scope : Nat) (exclusive : Bool)
  | duty (owner : Nat) (generation : Nat)
  | oneThread

def reference (w : Nat) (hw : 0 < w) (scope : Nat) (exclusive : Bool) :=
  Code.protect ((Code.ptr (R := Obligation) w hw).pair (.pureField Nat))
    (fun p => .lease ⟨p.1,p.2⟩ scope exclusive)

theorem noExtend (w : Nat) (hw : 0 < w) (p : Loc) (s t : Nat) (diff : s ≠ t) :
    ¬ Maps (reference w hw s false) (reference w hw t false)
      (p.addr,p.cell) (p.addr,p.cell) := by
  intro h
  have eq : [Obligation.lease p s false] = [.lease p t false] := h.keeps
  cases eq; exact diff rfl

theorem noUpgrade (w : Nat) (hw : 0 < w) (p : Loc) (s : Nat) :
    ¬ Maps (reference w hw s false) (reference w hw s true)
      (p.addr,p.cell) (p.addr,p.cell) := by
  intro h
  have eq : [Obligation.lease p s false] = [.lease p s true] := h.keeps
  cases eq

theorem noRetarget (w : Nat) (hw : 0 < w) (p : Addr) (s i j : Nat) (diff : i ≠ j) :
    let a := reference w hw s false
    a.mask (p,i) = a.mask (p,j) ∧ ¬ Maps a a (p,i) (p,j) := by
  refine ⟨rfl,fun h => ?_⟩
  have eq : [Obligation.lease ⟨p,i⟩ s false] = [.lease ⟨p,j⟩ s false] := h.keeps
  cases eq; exact diff rfl

theorem noThreadEscape :
    ¬ Maps (Code.protect (Code.pad 0) (fun _ => Obligation.oneThread))
      (Code.pad 0) () () := by
  intro h
  have bad : [Obligation.oneThread] = [] := h.keeps
  cases bad

theorem noDrop (a : Code R) (token : a.X → R) (x : a.X) :
    ¬ Maps (a.protect token) a x x := fun h => Code.noUnseal a token x h.keeps

theorem noCopy (a : Code R) (x : a.X) (linear : a.parts x ≠ []) :
    ¬ Maps a (a.pair a) x (x,x) := by
  intro h
  have eq : a.parts x = a.parts x ++ a.parts x := h.keeps
  have n := congrArg List.length eq
  rw [List.length_append] at n
  exact linear (List.eq_nil_of_length_eq_zero (by omega))
end Repr
