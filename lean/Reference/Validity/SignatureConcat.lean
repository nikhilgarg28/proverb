import Reference.Validity.TupleBoundary

/-! Splitting a signature at either contract marker must preserve
order, binding and rejection. These are scope equations only. The
calling convention keeps the two channels separate. -/
namespace Reference.Validity.SignatureConcat
open SignatureRefs SignatureRows
open VersionRead (Tree refs)

-- spec: fn.param.scope fn.contract.scope fn.result.named fn.contract.sugar
theorem append (s : Scope) (i : Nat) (xs ys : List Row) :
    after s i (xs ++ ys) = after (after s i xs) (i+xs.length) ys := by
  induction xs generalizing s i with
  | nil => rfl
  | cons x xs ih =>
    have eq : i + (xs.length + 1) = i+1+xs.length := by omega
    rw [List.cons_append,after,ih,after,List.length_cons,eq]

-- spec: fn.param.scope fn.contract.scope fn.result.named fn.contract.sugar
theorem split (s : Scope) (i : Nat) (xs ys : List Row) (out : List Slot) :
    Binds s i (xs ++ ys) out ↔
      ∃ a b, Binds s i xs a ∧ Binds (after s i xs) (i+xs.length) ys b ∧ out = a ++ b := by
  induction xs generalizing s i out with
  | nil =>
    constructor
    · intro h; exact ⟨_,_,.done,h,rfl⟩
    · rintro ⟨_,_,h,f,rfl⟩; cases h; exact f
  | cons x xs ih =>
    have eq : i + (xs.length + 1) = i+1+xs.length := by omega
    rw [List.cons_append,after,List.length_cons,eq]
    constructor
    · intro h; cases h with
      | next a b =>
        obtain ⟨_,_,p,q,rfl⟩ := (ih ..).mp b
        exact ⟨_,_,.next a p,q,rfl⟩
    · rintro ⟨_,_,h,f,rfl⟩
      cases h with
      | next p q => exact .next p ((ih ..).mpr ⟨_,_,q,f,rfl⟩)

-- spec: fn.contract.scope fn.result.named fn.contract.sugar
theorem later (s : Scope) (i : Nat) (pre post more : List Row)
    {x : Row} (atName : x.name = some n) (last : ∀ y ∈ post ++ more, y.name ≠ some n) :
    after (after s i (pre ++ x :: post)) (i+(pre ++ x :: post).length) more n =
      some (.slot (i+pre.length)) := by
  rw [← append,List.append_assoc,List.cons_append]
  exact latest s i pre (post ++ more) atName last

-- spec: fn.param.scope fn.contract.scope fn.result.named
theorem occurrence (h : Binds s i xs ys) {j : Nat} (pos : xs[j]? = some x) :
    ∃ y, ys[j]? = some y ∧ ∀ r, r ∈ refs y.type ↔
      ∃ n ∈ refs x.part.type, after s i (xs.take j) n = some r := by
  obtain ⟨_,m,g⟩ := position h pos
  exact ⟨_,m,origins g⟩

-- spec: fn.param.scope fn.contract.scope fn.result.named
theorem declared (h : Binds s i xs ys) (old : Earlier i s) {j : Nat}
    (pos : ys[j]? = some y) (k : Nat) (later : i+j ≤ k) :
    Root.slot k ∉ refs y.type := by
  intro m
  exact Nat.not_lt_of_ge later (before h old pos m)

-- spec: fn.contract.scope fn.result.named
theorem body_bound (h : Binds s i xs ys) (s0 : Earlier i s)
    (useSite : Resolves (after s i xs) a b) (m : Root.slot k ∈ refs b) :
    k < i+ys.length := by
  rw [← arity h]
  exact past useSite (earlier s0 xs) m

end Reference.Validity.SignatureConcat
