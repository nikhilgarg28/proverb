import Reference.Validity.ConstParameter
import Reference.Validity.ConstIdentity
import Reference.Validity.ConstOnce

/-! An environment supplies a value at each *resolved binder*. Its value
type and logical model can differ from those of every other binder. A
runtime read yields a value without consuming it or acquiring a place.
The store is arbitrary and does not include the substitution. -/
namespace Reference.Validity.ConstRead

-- spec: types.param.const.value
inductive Use where
  | runtime | logical | place
  deriving DecidableEq

-- spec: types.param.const.value
inductive Output (V M : Nat → Type) where
  | copy (i : Nat) (v : V i)
  | model (i : Nat) (v : M i)

variable {V M : Nat → Type} {S : Type}
    (env : (i : Nat) → V i) (view : (i : Nat) → V i → M i)

-- spec: types.param.const.value
inductive Reads : (Nat × Use) × S → Output V M × S → Prop where
  | runtime : Reads ((i,.runtime),s) (.copy i (env i),s)
  | logical : Reads ((i,.logical),s) (.model i (view i (env i)),s)

-- spec: types.param.const.value
def read : (Nat × Use) × S → Except Unit (Output V M × S)
  | ((i,.runtime),s) => .ok (.copy i (env i),s)
  | ((i,.logical),s) => .ok (.model i (view i (env i)),s)
  | ((_,.place),_) => .error ()

-- spec: types.param.const.value
theorem reads (input : (Nat × Use) × S) (out : Output V M × S) :
    read env view input = .ok out ↔ Reads env view input out := by
  constructor
  · rcases input with ⟨⟨i,u⟩,s⟩
    cases u <;> simp [read] <;> rintro rfl <;> constructor
  · intro h
    cases h <;> rfl

-- spec: types.param.const.value
def stage : Stage ((Nat × Use) × S) (Output V M × S) Unit :=
  Stage.ofDecision (read env view) (Reads env view) (reads env view)

-- spec: types.param.const.value
theorem not_place (i : Nat) (u : Use) (s : S) :
    read env view ((i,u),s) = .error () ↔ u = .place := by
  cases u <;> simp [read]

-- spec: types.param.const.value
theorem unchanged (i : Nat) (u : Use) (s : S) (o : Output V M) (t : S)
    (h : Reads env view ((i,u),s) (o,t)) : t = s := by
  cases h <;> rfl

/-- Intervening operations can change the store but cannot rebind a name. -/
-- spec: types.param.const.value
theorem stable (i : Nat) (u : Use) (s t : S) (o p : Output V M)
    (a : Reads env view ((i,u),s) (o,s')) (b : Reads env view ((i,u),t) (p,t')) :
    o = p ∧ s' = s ∧ t' = t := by
  cases a <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

-- spec: types.param.const.value
theorem modeled (i : Nat) (s t : S) (v : V i) (m : M i)
    (a : Reads env view ((i,.runtime),s) (.copy i v,s'))
    (b : Reads env view ((i,.logical),t) (.model i m,t')) :
    v = env i ∧ m = view i v := by
  cases a
  cases b
  exact ⟨rfl,rfl⟩

-- spec: types.param.const.value
theorem trace (uses : List ((Nat × Use) × S)) (out : List (Output V M × S)) :
    uses.mapM (read env view) = .ok out ↔ Each (Reads env view) uses out :=
  traverse _ _ uses (fun u _ => reads env view u) out

-- spec: types.param.const.value
theorem rejected (uses : List ((Nat × Use) × S)) :
    uses.mapM (read env view) = .error () ↔ ∃ i s, ((i, Use.place),s) ∈ uses := by
  induction uses with
  | nil => simp [pure, Except.pure]
  | cons head rest ih =>
    rcases head with ⟨⟨i,u⟩,s⟩
    rw [List.mapM_cons]
    cases u <;> cases h : rest.mapM (read env view) <;>
      simp_all [read, Bind.bind, Except.bind, pure, Except.pure]
    exact ⟨i,s,.inl ⟨rfl,rfl⟩⟩

open ConstIdentity

-- spec: types.param.const.value types.arg.const.same
theorem same_binder {A : Type} (i j : Nat) (known : Nat → List A → Option (V i))
    (eq : Same known (.parameter i) (.parameter j)) (s : S) :
    read env view ((i,.runtime),s) = .ok (.copy j (env j),s) := by
  have h := (parameter known i _).mp eq
  cases h
  rfl

open ConstParameter

-- spec: types.param.const.value types.param.const
theorem capacity (n : Nat) (s : S) :
    let get := read (V := fun _ => Nat) (M := fun _ => Nat) (fun _ => n) (fun _ => id)
    admit .function (supported .usize) = .ok .usize ∧
    get ((0,.runtime),s) = .ok (.copy 0 n,s) ∧
    get ((0,.logical),s) = .ok (.model 0 n,s) ∧
    get ((0,.place),s) = .error () := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Check capacity's contract for all instantiations at once. Both reads
are of the same declaration. No facts about the caller's length are used. -/
-- spec: types.param.const.value gen.const.once
theorem capacity_checked (s : S) :
    ConstOnce.obligations (fun _ => True) (.prove (fun n : Nat =>
      let get := read (V := fun _ => Nat) (M := fun _ => Nat) (fun _ => n) (fun _ => id)
      ∃ r, get ((0,.runtime),s) = .ok (.copy 0 r,s) ∧
        get ((0,.logical),s) = .ok (.model 0 r,s))) :=
  fun n _ => ⟨n, (capacity n s).2.1, (capacity n s).2.2.1⟩

end Reference.Validity.ConstRead
