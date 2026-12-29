import Reference.Validity.SignatureRefs
import Reference.Validity.PermissionPlan

/-! Ordered binders at one signature or tuple boundary. Kind and
mode are supplied by ordinary type classification. The result keeps
each position, including anonymous and erased positions, and forgets
the local spelling of each binder. -/
namespace Reference.Validity.SignatureRows
open SignatureRefs
open VersionRead (Tree refs)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
inductive Kind where
  | runtime | logical | proof | permission

-- spec: fn.param.scope fn.closure.type fn.closure.generic fn.closure.result
structure Part (A : Type) where
  mode : PermissionPlan.Mode
  kind : Kind
  type : Tree A

-- spec: fn.param.scope fn.closure.result
structure Row where
  name : Option Nat
  part : Part Nat

-- spec: fn.param.scope fn.closure.result
abbrev Slot := Part Root

-- spec: fn.param.scope fn.closure.result
def fill (x : Row) (y : Tree Root) : Slot := ⟨x.part.mode,x.part.kind,y⟩

-- spec: fn.param.scope fn.closure.result
def after (s : Scope) (i : Nat) : List Row → Scope
  | [] => s
  | x :: xs => after (extend s x.name i) (i+1) xs

-- spec: fn.param.scope fn.closure.result
theorem earlier (h : Earlier i s) (xs : List Row) : Earlier (i+xs.length) (after s i xs) := by
  induction xs generalizing s i with
  | nil => exact h
  | cons x xs ih =>
    rw [after,List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact ih (extended h x.name)

-- spec: fn.param.scope fn.closure.result
theorem fallback (s : Scope) (i n : Nat) (xs : List Row)
    (absent : ∀ x ∈ xs, x.name ≠ some n) : after s i xs n = s n := by
  induction xs generalizing s i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at absent
    rw [after,ih _ _ absent.2,extend,ite_eq_right absent.1]

-- spec: fn.param.scope fn.closure.result
theorem latest (s : Scope) (i : Nat) (pre post : List Row)
    (named : x.name = some n) (last : ∀ y ∈ post, y.name ≠ some n) :
    after s i (pre ++ x :: post) n = some (.slot (i+pre.length)) := by
  induction pre generalizing s i with
  | nil => rw [List.nil_append,after,fallback _ _ _ _ last,extend,ite_eq_left named]; rfl
  | cons y ys ih => rw [List.cons_append,after,ih,List.length_cons,Nat.succ_add,Nat.add_succ]

-- spec: fn.param.scope fn.closure.result
inductive Binds : Scope → Nat → List Row → List Slot → Prop where
  | done : Binds s i [] []
  | next : Resolves s x.part.type y → Binds (extend s x.name i) (i+1) xs ys →
      Binds s i (x :: xs) (fill x y :: ys)

-- spec: fn.param.scope fn.closure.result
def bindRows (s : Scope) (i : Nat) : List Row → Except Unit (List Slot)
  | [] => .ok []
  | x :: xs => do
    let y ← resolve s x.part.type
    let ys ← bindRows (extend s x.name i) (i+1) xs
    return fill x y :: ys

-- spec: fn.param.scope fn.closure.result
theorem bound (s : Scope) (i : Nat) (xs : List Row) (ys : List Slot) :
    bindRows s i xs = .ok ys ↔ Binds s i xs ys := by
  induction xs generalizing s i ys with
  | nil =>
    constructor
    · intro h; cases h; exact .done
    · intro h; cases h; rfl
  | cons x xs ih =>
    simp only [bindRows,bind_ok,resolved,ih,pure,Except.pure,Except.ok.injEq]
    constructor
    · rintro ⟨_,a,_,b,rfl⟩; exact .next a b
    · intro h; cases h with | next a b => exact ⟨_,a,_,b,rfl⟩

-- spec: fn.param.scope fn.closure.result
def stage (s : Scope) (i : Nat) := Stage.ofDecision (bindRows s i) (Binds s i) (bound s i)

-- spec: fn.param.scope fn.closure.type fn.closure.generic fn.closure.result
theorem position (h : Binds s i xs ys) {j : Nat} (pos : xs[j]? = some x) :
    ∃ y, ys[j]? = some (fill x y) ∧ Resolves (after s i (xs.take j)) x.part.type y := by
  induction h generalizing j with
  | done => cases pos
  | next a _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      cases pos; exact ⟨_,rfl,a⟩
    | succ j => exact ih pos

-- spec: fn.param.scope fn.closure.generic fn.closure.result
theorem before (h : Binds s i xs ys) (old : Earlier i s) {j : Nat}
    (pos : ys[j]? = some y) (mem : Root.slot k ∈ refs y.type) : k < i+j := by
  induction h generalizing j with
  | done => cases pos
  | next a _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at pos
      cases pos; exact past a old mem
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih (extended old _) pos

-- spec: fn.param.scope fn.closure.type fn.closure.generic fn.closure.result
theorem arity (h : Binds s i xs ys) : xs.length = ys.length := by
  induction h with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

-- spec: fn.param.scope fn.closure.result
theorem domain (s : Scope) (i : Nat) (xs : List Row) :
    (∃ ys, Binds s i xs ys) ↔ ∀ pre x rest, xs = pre ++ x :: rest →
      ∀ n ∈ refs x.part.type, ∃ r, after s i pre n = some r := by
  induction xs generalizing s i with
  | nil =>
    refine iff_of_true ⟨_,.done⟩ ?_
    intro pre x rest e; cases pre <;> cases e
  | cons x xs ih =>
    constructor
    · rintro ⟨_,h⟩ pre b rest eq
      cases h with
      | next a g =>
        cases pre with
        | nil => cases eq; exact (defined ..).mp ⟨_,a⟩
        | cons z zs =>
          cases (List.cons.inj eq).1
          exact (ih _ _).mp ⟨_,g⟩ zs b rest (List.cons.inj eq).2
    · intro h
      obtain ⟨_,a⟩ := (defined s x.part.type).mpr (h [] x xs rfl)
      obtain ⟨_,g⟩ := (ih (extend s x.name i) (i+1)).mpr
        (fun pre b rest eq => h (x :: pre) b rest (congrArg (x :: ·) eq))
      exact ⟨_,.next a g⟩

end Reference.Validity.SignatureRows
