import Reference.Validity.JoinJump

/-! A resolved Core signature has distinct binder positions. The
layout supplies snapshot types at legal field paths and the field
prefixes that are mentioned by sibling types. Formation is separate
from the availability of a value at any one jump. -/
namespace Reference.Validity.JoinHead
open VersionPath JoinRegion JoinJump JoinSubstitute VersionRead

-- spec: core.check.join core.check.loop
structure Layout where
  snapshot : Place → Option Nat
  dependencies : List Place

-- spec: core.check.join core.check.loop
def Allowed (l : Layout) (p : Place) (ty : Nat) :=
  l.snapshot p = some ty ∧ ∀ d ∈ l.dependencies, ¬ Covers d p

-- spec: core.check.join core.check.loop
def declare (l : Layout) (p : Place) : Except Unit Nat :=
  if l.dependencies.any (fun d => covers d p) then .error ()
  else match l.snapshot p with
    | none => .error ()
    | some t => .ok t

-- spec: core.check.join core.check.loop
theorem declared (l : Layout) (p : Place) (ty : Nat) :
    declare l p = .ok ty ↔ Allowed l p ty := by
  have clean : (l.dependencies.any fun d => covers d p) = false ↔
      ∀ d ∈ l.dependencies, ¬ Covers d p := by
    simp only [Bool.eq_false_iff,ne_eq,List.any_eq_true,covered]
    exact ⟨fun n d m h => n ⟨d,m,h⟩,fun g ⟨d,m,h⟩ => g d m h⟩
  rw [declare,Allowed,← clean]
  cases l.dependencies.any (fun d => covers d p) <;> cases l.snapshot p <;> simp

-- spec: core.check.join core.check.loop
def Bound (n i : Nat) : Name → Prop
  | .outer _ => True
  | .content j => j < n
  | .arg j => j < i

-- spec: core.check.join core.check.loop
def bound (n i : Nat) : Name → Bool
  | .outer _ => true
  | .content j => decide (j < n)
  | .arg j => decide (j < i)

-- spec: core.check.join core.check.loop
def InScope (n i : Nat) (t : Template) := ∀ r ∈ refs t, Bound n i r

-- spec: core.check.join core.check.loop
def inScope (n i : Nat) (t : Template) := (refs t).all (bound n i)

-- spec: core.check.join core.check.loop
theorem scoping (n i : Nat) (t : Template) :
    inScope n i t = true ↔ InScope n i t := by
  rw [inScope,List.all_eq_true,InScope]
  exact forall_congr' fun r => forall_congr' fun _ => by cases r <;> simp [bound,Bound]

-- spec: core.check.join core.check.loop
theorem realizable (env : Env) (t : Template) :
    InScope env.contents.length env.earlier.length t ↔ ∃ v, Reads env t v := by
  rw [scope,Scoped,InScope]
  apply forall_congr'
  intro r; apply forall_congr'; intro _
  cases r with
  | outer => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => trivial⟩
  | content i =>
    exact ⟨fun h => ⟨_,List.getElem?_eq_getElem h⟩,
      fun ⟨_,h⟩ => by obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h; exact lt⟩
  | arg i =>
    exact ⟨fun h => ⟨_,List.getElem?_eq_getElem h⟩,
      fun ⟨_,h⟩ => by obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h; exact lt⟩

-- spec: core.check.join core.check.loop
def well (n i : Nat) : List Template → Bool
  | [] => true
  | t::ts => inScope n i t && well n (i+1) ts

-- spec: core.check.join core.check.loop
def Ordered (n i : Nat) (ts : List Template) :=
  ∀ j t, ts[j]? = some t → InScope n (i+j) t

-- spec: core.check.join core.check.loop
theorem ordered (n i : Nat) (ts : List Template) : well n i ts = true ↔ Ordered n i ts := by
  induction ts generalizing i with
  | nil => simp [Ordered,well]
  | cons t ts ih =>
    rw [well,Bool.and_eq_true,scoping,ih]
    constructor
    · rintro ⟨h,tail⟩ (_|j) q m
      · cases m; exact h
      · rw [List.getElem?_cons_succ] at m
        rw [show i+j.succ = i+1+j by omega]
        exact tail j q m
    · intro all
      refine ⟨all 0 t rfl,fun j q m => ?_⟩
      rw [show i+1+j = i+j.succ by omega]
      exact all j.succ q m

-- spec: core.check.join core.check.loop
structure Context where
  fresh : List (Place × Nat)
  parameters : List Template

-- spec: core.check.join core.check.loop
def form (l : Layout) (sig : Signature) : Except Unit Context :=
  if well sig.listed.length 0 sig.parameters then do
    let types ← sig.listed.mapM (declare l)
    return ⟨sig.listed.zip types,sig.parameters⟩
  else .error ()

-- spec: core.check.join core.check.loop
def Forms (l : Layout) (sig : Signature) (c : Context) :=
  Ordered sig.listed.length 0 sig.parameters ∧
    ∃ types, Each (Allowed l) sig.listed types ∧
      c = ⟨sig.listed.zip types,sig.parameters⟩

-- spec: core.check.join core.check.loop
theorem formed (l : Layout) (sig : Signature) (c : Context) :
    form l sig = .ok c ↔ Forms l sig c := by
  rw [form,guard_success,ordered,bind_ok,Forms]
  simp only [pure,Except.pure,Except.ok.injEq]
  apply and_congr Iff.rfl
  exact exists_congr fun types => and_congr
    (traverse _ _ _ (fun p _ => declared l p) types) eq_comm

-- spec: core.check.join core.check.loop
def stage (l : Layout) : Stage Signature Context Unit :=
  Stage.ofDecision (form l) (Forms l) (formed l)

-- spec: core.check.join core.check.loop
theorem table (h : Forms l sig c) :
    c.fresh.map Prod.fst = sig.listed ∧ c.parameters = sig.parameters ∧
      ∀ b ∈ c.fresh, Allowed l b.1 b.2 := by
  obtain ⟨_,ts,ok,rfl⟩ := h
  suffices ∀ (xs : List Place) ys, Each (Allowed l) xs ys →
      (xs.zip ys).map Prod.fst = xs ∧ ∀ b ∈ xs.zip ys, Allowed l b.1 b.2 by
    exact ⟨(this _ _ ok).1,rfl,(this _ _ ok).2⟩
  intro xs ys each; induction each with
  | nil => exact ⟨rfl,by simp⟩
  | cons a _ ih =>
    rw [List.zip_cons_cons,List.map_cons,List.forall_mem_cons,ih.1]
    exact ⟨rfl,a,ih.2⟩

end Reference.Validity.JoinHead
