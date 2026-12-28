import Reference.Validity.Stage

/-! Free occurrences in resolved entry types. Record occurrences inside
indices and associated arguments before the ordinary permission type is
normalized. Referring to a captured local, even in a nested index, stays
a reference to a local. A generic binder and a local have distinct identities. -/
namespace Reference.Validity.ClosureMentions

-- spec: fn.closure.needs.about
inductive Name where
  | typeName (n : Nat)
  | generic (n : Nat)
  | key (n : Nat)
  | parameter (n : Nat)
  | localVar (n : Nat)
  deriving DecidableEq

-- spec: fn.closure.needs.about
structure Scope where
  types : List Nat
  generics : List Nat
  keys : List Nat

-- spec: fn.closure.needs.about
inductive Allowed (s : Scope) : Name → Prop where
  | typeName : n ∈ s.types → Allowed s (.typeName n)
  | generic : n ∈ s.generics → Allowed s (.generic n)
  | key : n ∈ s.keys → Allowed s (.key n)

-- spec: fn.closure.needs.about
def present (ns : List Nat) (n : Nat) := ns.any (fun m => decide (n = m))

-- spec: fn.closure.needs.about
theorem present_iff (ns : List Nat) (n : Nat) : present ns n = true ↔ n ∈ ns := by
  simp only [present,List.any_eq_true,decide_eq_true_eq]
  exact ⟨by rintro ⟨m,h,rfl⟩; exact h,fun h => ⟨_,h,rfl⟩⟩

-- spec: fn.closure.needs.about
def visible (s : Scope) : Name → Bool
  | .typeName n => present s.types n
  | .generic n => present s.generics n
  | .key n => present s.keys n
  | .parameter _ | .localVar _ => false

-- spec: fn.closure.needs.about
theorem allows (s : Scope) (x : Name) : visible s x = true ↔ Allowed s x := by
  constructor
  · cases x <;> simp only [visible,present_iff] <;>
      first | exact Allowed.typeName | exact Allowed.generic | exact Allowed.key | intro h; cases h
  · intro h; cases h <;> rw [visible,present_iff] <;> assumption

-- spec: fn.closure.needs.about
inductive Node where
  | closed
  | ref (x : Name)
  | both (f a : Node)

-- spec: fn.closure.needs.about
def names : Node → List Name
  | .closed => []
  | .ref x => [x]
  | .both f a => names f ++ names a

-- spec: fn.closure.needs.about
inductive Admits (s : Scope) : Node → List Nat → Prop where
  | closed : Admits s .closed []
  | typeName : n ∈ s.types → Admits s (.ref (.typeName n)) []
  | generic : n ∈ s.generics → Admits s (.ref (.generic n)) []
  | key : n ∈ s.keys → Admits s (.ref (.key n)) [n]
  | both : Admits s f xs → Admits s a ys → Admits s (.both f a) (xs ++ ys)

-- spec: fn.closure.needs.about
def keyOf : Name → Option Nat
  | .key k => some k
  | _ => none

-- spec: fn.closure.needs.about
def scan (s : Scope) (x : Node) : Except Unit (List Nat) :=
  if (names x).all (visible s) then .ok ((names x).filterMap keyOf) else .error ()

-- spec: fn.closure.needs.about
theorem characterized (s : Scope) (x : Node) (ks : List Nat) :
    Admits s x ks ↔ (∀ n ∈ names x, Allowed s n) ∧ ks = (names x).filterMap keyOf := by
  constructor
  · intro h; induction h with
    | closed => simp [names]
    | typeName m => exact ⟨by simpa [names] using Allowed.typeName m,rfl⟩
    | generic m => exact ⟨by simpa [names] using Allowed.generic m,rfl⟩
    | key m => exact ⟨by simpa [names] using Allowed.key m,rfl⟩
    | both _ _ l r =>
      simp only [names,List.filterMap_append,List.mem_append]
      exact ⟨fun n h => h.elim (l.1 n) (r.1 n),by rw [l.2,r.2]⟩
  · rintro ⟨ok,rfl⟩
    induction x with
    | closed => exact .closed
    | ref n =>
      have a := ok n List.mem_cons_self
      cases a with
      | typeName m => exact .typeName m
      | generic m => exact .generic m
      | key m => exact .key m
    | both f a l r =>
      rw [names,List.filterMap_append]
      exact .both (l (fun _ m => ok _ (List.mem_append_left _ m)))
        (r (fun _ m => ok _ (List.mem_append_right _ m)))

-- spec: fn.closure.needs.about
theorem scanned (s : Scope) (x : Node) (ks : List Nat) :
    scan s x = .ok ks ↔ Admits s x ks := by
  rw [scan,characterized]
  split
  · rename_i h
    simp only [List.all_eq_true,allows] at h
    rw [Except.ok.injEq]
    exact ⟨fun m => ⟨h,m.symm⟩,fun u => u.2.symm⟩
  · rename_i h
    simp only [List.all_eq_true,allows] at h
    exact iff_of_false (by intro e; cases e) (fun u => h u.1)

-- spec: fn.closure.needs.about
def stage (s : Scope) := Stage.ofDecision (scan s) (Admits s) (scanned s)

-- spec: fn.closure.needs.about
theorem local_rejected (s : Scope) (x : Node) (n : Nat)
    (bad : Name.parameter n ∈ names x ∨ Name.localVar n ∈ names x) :
    scan s x = .error () := by
  cases h : scan s x with
  | error e => cases e; rfl
  | ok ks =>
    have all := ((characterized ..).mp ((scanned ..).mp h)).1
    rcases bad with m | m <;> cases all _ m

-- spec: fn.closure.needs.about
theorem exactly (ok : Admits s x ks) (k : Nat) :
    k ∈ ks ↔ Name.key k ∈ names x := by
  rw [((characterized ..).mp ok).2,List.mem_filterMap]
  constructor
  · rintro ⟨n,m,h⟩; cases n <;> simp [keyOf] at h; subst k; exact m
  · intro m; exact ⟨_,m,rfl⟩

end Reference.Validity.ClosureMentions
