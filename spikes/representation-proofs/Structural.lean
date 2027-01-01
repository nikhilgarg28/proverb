import Decode
/- Compile the existing coerce model, including its zero-length sentinel,
   from layouts for its nominal leaves. No axiom about a pair of types. -/
namespace Repr
open Proverb.Coerce
variable {B : Basis} {R : Type}

structure BasisKit (B : Basis) (R : Type) where
  code : B.B → Code R
  val : ∀ b, B.Val b → (code b).X
  inj : ∀ b, Function.Injective (val b)
  width : ∀ b, (code b).n = B.size b

namespace BasisKit
variable (k : BasisKit B R)
def leaf : Part B → Code R
  | .base b => k.code b
  | .none _ => Code.pad 0

def value : ∀ p : Part B, p.Val → (k.leaf p).X
  | .base b => k.val b
  | .none _ => fun _ => ()

theorem leaf_inj (p : Part B) : Function.Injective (k.value p) := by
  cases p with
  | base b => exact k.inj b
  | none _ => exact fun x y _ => @Subsingleton.elim Unit _ x y

abbrev Record := (p : Part B) × (k.leaf p).G
def info (c : Cell B) : k.Record := ⟨c.1, (k.leaf c.1).ghost (k.value c.1 c.2)⟩
def pattern (c : Cell B) := (k.leaf c.1).mask (k.value c.1 c.2)
def parts (c : Cell B) := (k.leaf c.1).parts (k.value c.1 c.2)
def claims (r : k.Record) := (k.leaf r.1).stored r.2

theorem determine (l r : List (Cell B)) (m : Image)
    (g : l.map k.info = r.map k.info)
    (a : Fits (l.flatMap k.pattern) m) (b : Fits (r.flatMap k.pattern) m) : l = r := by
  induction l generalizing r m with
  | nil => cases r <;> simp_all
  | cons c cs ih =>
    cases r with
    | nil => cases g
    | cons d ds =>
      rcases c with ⟨p,x⟩
      rcases d with ⟨q,y⟩
      obtain ⟨head,tail⟩ := List.cons.inj g
      have h : p = q := congrArg Sigma.fst head
      subst q
      have eg : (k.leaf p).ghost (k.value p x) = (k.leaf p).ghost (k.value p y) :=
        eq_of_heq (Sigma.mk.inj head).2
      simp only [List.flatMap_cons,split,pattern,Code.width] at a b
      have eq := k.leaf_inj p ((k.leaf p).unique _ _ _ eg a.1 b.1)
      rw [eq, ih ds _ tail a.2 b.2]

theorem account (l : List (Cell B)) : (l.map k.info).flatMap k.claims = l.flatMap k.parts := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [info,claims,parts,Code.count] at ih ⊢; exact ih

theorem span (p : Part B) (l : List (Cell B)) (h : ∀ c ∈ l, c.1 = p) :
    (l.flatMap k.pattern).length = l.length * p.size := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have eq : (k.leaf c.1).n = p.size := by
      rw [h c (by simp)]
      cases p with
      | base b => exact k.width b
      | none _ => rfl
    simp only [List.flatMap_cons,List.length_append,pattern,Code.width,eq,List.length_cons]
    rw [Nat.succ_mul,Nat.add_comm]
    exact congrArg (· + p.size) (ih (fun d hd => h _ (by simp [hd])))

/-- Index an unsized shape by the actual number of parts. This counts
    zero-sized cells. The count never comes from division by byte size. -/
def run (a : Shape B) (n : Nat) : Code R where
  X := {x : a.Val // (a.parts x).length = n}
  G := List k.Record
  n := n * a.part.size
  mask x := (a.parts x.val).flatMap k.pattern
  ghost x := (a.parts x.val).map k.info
  parts x := (a.parts x.val).flatMap k.parts
  stored g := g.flatMap k.claims
  width x := by rw [k.span _ _ (a.tags _),x.property]
  count x := k.account _
  unique x y m g h w := Subtype.ext (a.inj _ _ (k.determine _ _ m g h w))

abbrev atCount (a : Shape B) (n : Nat) := {x : a.Val // (a.parts x).length = n}

theorem same {a b : Shape B} {n : Nat} (x : atCount a n) (y : atCount b n)
    (h : Same a b x.val y.val) :
    Maps (k.run a n) (k.run b n) x y := by
  unfold Same at h
  constructor
  · change Covers ((a.parts x.val).flatMap k.pattern) ((b.parts y.val).flatMap k.pattern)
    rw [h]
    exact fun _ ht => ht
  · exact congrArg (List.flatMap k.parts) h

theorem sized {a b : Ty B} {x : a.Val} {y : b.Val}
    (h : Same a.toShape b.toShape x y) :
    a.align = b.align ∧
    Maps (k.run a.toShape a.count) (k.run b.toShape b.count) (⟨x,a.len x⟩ : atCount a.toShape _)
      (⟨y,b.len y⟩ : atCount b.toShape _) := by
  have c := coerces_of_same h
  refine ⟨(coerces_layout c).2, ?_⟩
  constructor
  · change Covers ((a.parts x).flatMap k.pattern) ((b.parts y).flatMap k.pattern)
    unfold Same at h
    rw [h]
    exact fun _ ht => ht
  · exact congrArg (List.flatMap k.parts) h

theorem flatten (a : Ty B) {m n : Nat} (hn : 0 < n)
    (x : (arr (arr a n) m).Val) :
    ∃ y : (arr a (m*n)).Val,
      Same (arr (arr a n) m).toShape (arr a (m*n)).toShape x y ∧
      Maps (k.run (arr (arr a n) m).toShape (arr (arr a n) m).count)
        (k.run (arr a (m*n)).toShape (arr a (m*n)).count)
        (⟨x,(arr (arr a n) m).len x⟩ : atCount (arr (arr a n) m).toShape _)
        (⟨y,(arr a (m*n)).len y⟩ : atCount (arr a (m*n)).toShape _) := by
  obtain ⟨y,h⟩ := (array_join_takes (T := a) (U := a) (m := m) (n := n) (k := m*n)
    ⟨rfl,rfl⟩ hn rfl x).mpr (fun _ _ => ⟨_,rfl⟩)
  exact ⟨y,h,(k.sized h).2⟩
end BasisKit
end Repr
