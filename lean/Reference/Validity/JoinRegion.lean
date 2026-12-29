import Reference.Validity.VersionRead
import Reference.Validity.Traversal

/-! A region is rooted at a local. Compare paths by field prefix.
Indices, ranges, variant steps and Merged sides are removed by the
surface projection judgment before addressing Core parameters. -/
namespace Reference.Validity.JoinRegion
open VersionPath

-- spec: elab.join core.check.join core.check.loop
def Covers (p q : Place) := p.home = q.home ∧ p.path <+: q.path

-- spec: elab.join core.check.join core.check.loop
def starts : List Nat → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | i::ps,j::qs => decide (i = j) && starts ps qs

-- spec: elab.join core.check.join core.check.loop
theorem prefix_iff (p q : List Nat) : starts p q = true ↔ p <+: q := by
  induction p generalizing q with
  | nil => exact ⟨fun _ => ⟨q,rfl⟩,fun _ => rfl⟩
  | cons i ps ih =>
    cases q with
    | nil => exact ⟨fun h => (by cases h),fun ⟨_,eq⟩ => (by cases eq)⟩
    | cons j qs =>
      rw [starts,Bool.and_eq_true,decide_eq_true_eq,ih]
      constructor
      · rintro ⟨rfl,xs,rfl⟩; exact ⟨xs,rfl⟩
      · rintro ⟨xs,eq⟩
        rw [List.cons_append,List.cons.injEq] at eq
        exact ⟨eq.1,xs,eq.2⟩

-- spec: elab.join core.check.join core.check.loop
def covers (p q : Place) := decide (p.home = q.home) && starts p.path q.path

-- spec: elab.join core.check.join core.check.loop
theorem covered (p q : Place) : covers p q = true ↔ Covers p q := by
  rw [covers,Bool.and_eq_true,decide_eq_true_eq,prefix_iff,Covers]

-- spec: elab.join core.check.join core.check.loop
theorem self (p : Place) : Covers p p := ⟨rfl,[],List.append_nil _⟩

-- spec: elab.join core.check.join core.check.loop
theorem trans (h : Covers p q) (g : Covers q r) : Covers p r := by
  obtain ⟨a,xs,b⟩ := h
  obtain ⟨c,ys,d⟩ := g
  exact ⟨a.trans c,xs ++ ys,by rw [← List.append_assoc,b,d]⟩

-- spec: elab.join core.check.join core.check.loop
theorem shorter (h : Covers p q) (ne : p ≠ q) : p.path.length < q.path.length := by
  rcases p with ⟨a,ps⟩; rcases q with ⟨b,qs⟩
  obtain ⟨eq,xs,ends⟩ := h
  change a = b at eq
  change ps ++ xs = qs at ends
  subst b qs
  cases xs with
  | nil => exact (ne (by rw [List.append_nil])).elim
  | cons => simp only [List.length_append,List.length_cons]; omega

-- spec: elab.join core.check.join core.check.loop
theorem split (p q : Place) : Overlap p q ↔ Covers p q ∨ Covers q p := by
  constructor
  · rintro ⟨a,b|b⟩
    · exact .inl ⟨a,b⟩
    · exact .inr ⟨a.symm,b⟩
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · exact ⟨a,.inl b⟩
    · exact ⟨a.symm,.inr b⟩

-- spec: elab.join core.check.join core.check.loop
theorem ordered (left : Covers p r) (right : Covers q r) :
    Covers p q ∨ Covers q p := by
  have h : p.home = q.home := left.1.trans right.1.symm
  have prefixOrder (xs ys zs : List Nat) (a : xs <+: zs) (b : ys <+: zs) :
      xs <+: ys ∨ ys <+: xs := by
    induction zs generalizing xs ys with
    | nil =>
      obtain ⟨t,eq⟩ := a
      cases xs with
      | nil => exact .inl ⟨_,rfl⟩
      | cons => cases eq
    | cons z zs ih =>
      rw [← prefix_iff] at a b
      cases xs with
      | nil => exact .inl ⟨_,rfl⟩
      | cons x xs =>
        cases ys with
        | nil => exact .inr ⟨_,rfl⟩
        | cons y ys =>
          rw [starts,Bool.and_eq_true,decide_eq_true_eq,prefix_iff] at a b
          obtain ⟨rfl,xa⟩ := a; obtain ⟨rfl,yb⟩ := b
          rcases ih xs ys xa yb with ⟨t,eq⟩|⟨t,eq⟩
          · exact .inl ⟨t,by rw [List.cons_append,eq]⟩
          · exact .inr ⟨t,by rw [List.cons_append,eq]⟩
  exact (split ..).mp ⟨h,prefixOrder _ _ _ left.2 right.2⟩

end Reference.Validity.JoinRegion
