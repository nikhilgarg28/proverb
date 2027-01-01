import Transport

/- Compositional layouts of *values*. Runtime data and provenance come
   from the storage. Ghost data comes from the logical record. -/
namespace Repr
open Proverb.Machine Proverb.Machine.Transport
abbrev Image := List AByte
abbrev Mask := List (Option AByte)

def Fits : Mask → Image → Prop
  | [], [] => True
  | s :: ss, v :: vs => (s = none ∨ s = some v) ∧ Fits ss vs
  | _, _ => False

def sparse (p : Mask) : Image := p.map (·.getD .uninit)

theorem length {p : Mask} {m : Image} (h : Fits p m) : p.length = m.length := by
  induction p generalizing m with
  | nil => cases m <;> simp_all [Fits]
  | cons a p ih =>
    cases m with
    | nil => cases h
    | cons b m => exact congrArg Nat.succ (ih h.2)

theorem realized (p : Mask) : Fits p (sparse p) := by
  induction p with
  | nil => trivial
  | cons a p ih => cases a <;> simp [sparse, Fits] at ih ⊢ <;> assumption

theorem concrete (m n : Image) : Fits (m.map some) n ↔ m = n := by
  induction m generalizing n with
  | nil => cases n <;> simp [Fits]
  | cons x m ih => cases n <;> simp [Fits,ih]

theorem split (p q : Mask) (m : Image) :
    Fits (p ++ q) m ↔ Fits p (m.take p.length) ∧ Fits q (m.drop p.length) := by
  induction p generalizing m with
  | nil => simp [Fits]
  | cons a p ih => cases m <;> simp [Fits,ih,and_assoc]

theorem merge {p q : Mask} {m n : Image} (h : Fits p m) (k : Fits q n) :
    Fits (p ++ q) (m ++ n) := by
  rw [split,length h,List.take_left,List.drop_left]
  exact ⟨h,k⟩

def Covers (p q : Mask) := ∀ m, Fits p m → Fits q m

theorem Covers.size {p q : Mask} (h : Covers p q) : p.length = q.length :=
  (length (realized p)).trans (length (h _ (realized p))).symm

theorem Covers.seq {p q r s : Mask} (a : Covers p q) (b : Covers r s) :
    Covers (p ++ r) (q ++ s) := by
  intro m h
  rw [split] at h ⊢
  rw [← a.size]
  exact ⟨a _ h.1,b _ h.2⟩

theorem noReadHole (p : Mask) (v : UInt8) (q : Mask) :
    ¬ Covers (none :: p) (some (.data v) :: q) := by
  intro h
  have bad := (h _ (realized _)).1
  simp at bad

theorem noForgePointer (b : UInt8) (a : Addr) (i : Nat) (p q : Mask) :
    ¬ Covers (some (.data b) :: p) (some (.ptr a i) :: q) := by
  intro h
  have bad := (h _ (realized _)).1
  simp at bad

/-- Protected entries R carry the exact nominal identity of a resource or
    opaque obligation. The constructor of each layout defines its sequence
    on values and independently on ghost records. -/
structure Code (R : Type) where
  X : Type
  G : Type
  n : Nat
  mask : X → Mask
  ghost : X → G
  parts : X → List R
  stored : G → List R
  width : ∀ x, (mask x).length = n
  count : ∀ x, stored (ghost x) = parts x
  unique : ∀ x y m, ghost x = ghost y → Fits (mask x) m → Fits (mask y) m → x = y

namespace Code
variable {R : Type}

def scalar (A : Type) (n : Nat) (bits : A → Image)
    (width : ∀ a, (bits a).length = n) (inj : Function.Injective bits) : Code R where
  X := A
  G := Unit
  n := n
  mask x := (bits x).map some
  ghost _ := ()
  parts _ := []
  stored _ := []
  width x := by simp [width]
  count _ := rfl
  unique _ _ _ _ h k := inj (((concrete _ _).mp h).trans ((concrete _ _).mp k).symm)

def byte : Code R := scalar UInt8 1 (fun b => [.data b]) (fun _ => rfl)
  (by intro x y h; simpa using h)

def ptr (w : Nat) (pos : 0 < w) : Code R :=
  scalar Addr w (fun a => (List.range w).map (AByte.ptr a))
    (by simp) (by
      intro a b h
      have e := congrArg (fun bs : Image => bs[0]?) h
      simp [pos] at e
      exact e)

def pureField (A : Type) : Code R where
  X := A
  G := A
  n := 0
  mask _ := []
  ghost := id
  parts _ := []
  stored _ := []
  width _ := rfl
  count _ := rfl
  unique _ _ _ e _ _ := e

def token : Code R where
  X := R
  G := R
  n := 0
  mask _ := []
  ghost := id
  parts r := [r]
  stored r := [r]
  width _ := rfl
  count _ := rfl
  unique _ _ _ e _ _ := e

def pad (n : Nat) : Code R where
  X := Unit
  G := Unit
  n := n
  mask _ := List.replicate n none
  ghost _ := ()
  parts _ := []
  stored _ := []
  width _ := List.length_replicate
  count _ := rfl
  unique _ _ _ _ _ _ := Subsingleton.elim _ _

abbrev pair (a b : Code R) : Code R where
  X := a.X × b.X
  G := a.G × b.G
  n := a.n + b.n
  mask x := a.mask x.1 ++ b.mask x.2
  ghost x := (a.ghost x.1,b.ghost x.2)
  parts x := a.parts x.1 ++ b.parts x.2
  stored g := a.stored g.1 ++ b.stored g.2
  width _ := by simp [a.width,b.width]
  count _ := by simp [a.count,b.count]
  unique x y m e h k := by
    rw [split,a.width] at h k
    exact Prod.ext (a.unique _ _ _ (congrArg Prod.fst e) h.1 k.1)
      (b.unique _ _ _ (congrArg Prod.snd e) h.2 k.2)

def array (a : Code R) : Nat → Code R
  | 0 => pad 0
  | n+1 => pair a (array a n)

theorem arraySize (a : Code R) (n : Nat) : (array a n).n = n * a.n := by
  induction n with
  | zero => simp [array,pad]
  | succ n ih => change a.n + (array a n).n = _; rw [ih,Nat.succ_mul,Nat.add_comm]

/-- Erased discriminant for a union. For an enum include a fixed physical
    tag in each branch. Inactive payload bytes are pads. -/
def choice (a b : Code R) (same : b.n = a.n) : Code R where
  X := Sum a.X b.X
  G := Sum a.G b.G
  n := a.n
  mask := Sum.elim a.mask b.mask
  ghost := Sum.elim (Sum.inl ∘ a.ghost) (Sum.inr ∘ b.ghost)
  parts := Sum.elim a.parts b.parts
  stored := Sum.elim a.stored b.stored
  width x := by cases x <;> simp [a.width,b.width,same]
  count x := by cases x <;> simp [a.count,b.count]
  unique x y m e h k := by
    cases x <;> cases y <;> simp at e h k ⊢
    · exact a.unique _ _ m e h k
    · exact b.unique _ _ m e h k

def refine (a : Code R) (p : a.X → Prop) : Code R where
  X := {x : a.X // p x}
  G := a.G
  n := a.n
  mask x := a.mask x.val
  ghost x := a.ghost x.val
  parts x := a.parts x.val
  stored := a.stored
  width x := a.width x.val
  count x := a.count x.val
  unique _ _ _ e h k := Subtype.ext (a.unique _ _ _ e h k)

def tag (v : UInt8) : Code R := refine byte (fun b => b = v)

/-- An opaque nominal owner carries its full snapshot in the erased record.
    Its mark represents the additional duty (e.g. destruction), independently
    of the permissions in its contents. -/
def protect (a : Code R) (mark : a.X → R) : Code R where
  X := a.X
  G := a.X
  n := a.n
  mask := a.mask
  ghost := id
  parts x := mark x :: a.parts x
  stored x := mark x :: a.stored (a.ghost x)
  width := a.width
  count x := by simp [a.count]
  unique _ _ _ e _ _ := e

theorem noUnseal (a : Code R) (mark : a.X → R) (x : a.X) :
    (protect a mark).parts x ≠ a.parts x := by
  intro h
  have l := congrArg List.length h
  simp [protect] at l

theorem sameSealed (a : Code R) (mark : a.X → R) (inj : Function.Injective mark)
    (x y : a.X) (eq : (protect a mark).parts x = (protect a mark).parts y) : x = y :=
  inj (List.cons.inj eq).1
end Code
end Repr
