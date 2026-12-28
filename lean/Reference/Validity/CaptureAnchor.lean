import Reference.Validity.CaptureResolution
import Reference.Validity.VersionRead

/-! The prefix contains preceding resolved entries, in source order.
Resolve free roots against named immutable captures, including shared
borrows. The ordinary duplicate-name check owns uniqueness of the
written names. A type-only capture never introduces its provider's name. -/
namespace Reference.Validity.CaptureAnchor
open CaptureResolution (Binding)
open VersionPath
open VersionRead

-- spec: fn.capture.about fn.capture.entry
def stable : Binding → Option Nat
  | .value .take h | .value .read h => some h
  | .value .write _ | .mutable _ | .byType .. => none

-- spec: fn.capture.about
inductive Names : Binding → Nat → Prop where
  | owned : Names (.value .take h) h
  | shared : Names (.value .read h) h

-- spec: fn.capture.about fn.capture.entry
theorem stable_iff (b : Binding) (h : Nat) : stable b = some h ↔ Names b h := by
  constructor
  · rcases b with ⟨_|_|_,_⟩|_|_ <;> intro e <;> cases e <;> constructor
  · intro e; cases e <;> rfl

-- spec: fn.capture.about
inductive At (h : Nat) : List Binding → Nat → Prop where
  | here : Names b h → At h (b :: bs) 0
  | later : ¬Names b h → At h bs i → At h (b :: bs) (i+1)

-- spec: fn.capture.about
def locate (h : Nat) : List Binding → Option Nat
  | [] => none
  | b :: bs => if stable b = some h then some 0 else (locate h bs).map Nat.succ

-- spec: fn.capture.about
theorem located (h : Nat) (bs : List Binding) (i : Nat) :
    locate h bs = some i ↔ At h bs i := by
  constructor
  · induction bs generalizing i with
    | nil => intro e; cases e
    | cons b bs ih =>
      rw [locate]; split
      · next e => intro g; cases g; exact .here ((stable_iff ..).mp e)
      · next e =>
        rw [Option.map_eq_some_iff]
        rintro ⟨k,g,rfl⟩
        exact .later (fun r => e ((stable_iff ..).mpr r)) (ih k g)
  · intro p; induction p with
    | here e => rw [locate,ite_eq_left ((stable_iff ..).mpr e)]
    | later e _ ih =>
      rw [locate,ite_eq_right (fun r => e ((stable_iff ..).mp r)),ih]; rfl

-- spec: fn.capture.about
theorem slot (a : At h bs i) :
    ∃ b, bs[i]? = some b ∧ Names b h := by
  induction a with
  | here e => exact ⟨_,rfl,e⟩
  | later _ _ ih => obtain ⟨b,p,e⟩ := ih; exact ⟨b,p,e⟩

-- spec: fn.capture.about
theorem available (h : Nat) (bs : List Binding) :
    (locate h bs).isSome = true ↔ ∃ b ∈ bs, Names b h := by
  induction bs with
  | nil => simp [locate]
  | cons b bs ih =>
    simp only [locate,List.mem_cons]
    rw [show (∃ c, (c = b ∨ c ∈ bs) ∧ Names c h) ↔ Names b h ∨ ∃ c ∈ bs, Names c h from by
      constructor
      · rintro ⟨c,rfl|m,e⟩
        · exact .inl e
        · exact .inr ⟨c,m,e⟩
      · rintro (a|⟨c,m,e⟩)
        · exact ⟨b,.inl rfl,a⟩
        · exact ⟨c,.inr m,e⟩]
    rw [← stable_iff,← ih]
    split <;> simp_all only [Option.isSome_some,Option.isSome_map,true_or,false_or]

-- spec: fn.capture.about
def dest (bs : List Binding) (p : Place) : Place :=
  ⟨(locate p.home bs).getD 0,p.path⟩

-- spec: fn.capture.about
def Covered (bs : List Binding) (x : Tree Place) :=
  ∀ p ∈ refs x, ∃ b ∈ bs, Names b p.home

-- spec: fn.capture.about
def rewriteType (bs : List Binding) (x : Tree Place) : Except Unit (Tree Place) :=
  if (refs x).all (fun p => (locate p.home bs).isSome)
  then .ok (subst (dest bs) x) else .error ()

-- spec: fn.capture.about
def Rebased (bs : List Binding) (x y : Tree Place) :=
  Covered bs x ∧ y = subst (dest bs) x

-- spec: fn.capture.about
theorem rebased (bs : List Binding) (x y : Tree Place) :
    rewriteType bs x = .ok y ↔ Rebased bs x y := by
  unfold rewriteType Rebased Covered
  split
  · next h => simp only [List.all_eq_true,available] at h; rw [Except.ok.injEq]; exact ⟨fun g => ⟨h,g.symm⟩,fun g => g.2.symm⟩
  · next no => simp only [List.all_eq_true,available] at no; exact iff_of_false (by intro g; cases g) (fun g => no g.1)

-- spec: fn.capture.about
def stage (bs : List Binding) := Stage.ofDecision (rewriteType bs) (Rebased bs) (rebased bs)

-- spec: fn.capture.about fn.capture.fact
theorem anchor (yes : Covered bs x) (p : Place) (m : p ∈ refs x) :
    ∃ b, bs[(dest bs p).home]? = some b ∧ Names b p.home ∧ (dest bs p).path = p.path := by
  have found := (available ..).mpr (yes p m)
  cases e : locate p.home bs with
  | none => rw [e] at found; cases found
  | some i =>
    obtain ⟨b,t,n⟩ := slot ((located ..).mp e)
    simp only [dest,e,Option.getD_some]
    exact ⟨_,t,n,trivial⟩

end Reference.Validity.CaptureAnchor
