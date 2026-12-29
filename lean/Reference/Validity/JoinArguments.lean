import Reference.Validity.JoinSubstitute

/-! The ordinary logical term judgment checks a value at its
specialized type and threads the permission context. Checking one
jump does not make its evidence available on another path. -/
namespace Reference.Validity.JoinArguments
open JoinFrame JoinSubstitute

variable {S : Type}

-- spec: core.check.join core.check.loop
abbrev Checker (S : Type) := Term → Term → Stage S S Unit

variable (check : Checker S)

-- spec: core.check.join core.check.loop
inductive Passes : Env → List Template → List Term → S → S → Prop where
  | done : Passes env [] [] s s
  | next : Reads env t ty → (check ty x).valid s mid →
      Passes (push env x) ts xs mid dst → Passes env (t::ts) (x::xs) s dst

-- spec: core.check.join core.check.loop
def pass (env : Env) : List Template → List Term → S → Except Unit S
  | [],[],s => .ok s
  | t::ts,x::xs,s => do
    let some ty := instantiate env t | throw ()
    let mid ← (check ty x).check s
    pass (push env x) ts xs mid
  | _,_,_ => .error ()

-- spec: core.check.join core.check.loop
theorem cons (env : Env) (t : Template) (ts : List Template) (x : Term)
    (xs : List Term) (s dst : S) :
    pass check env (t::ts) (x::xs) s = .ok dst ↔
      ∃ ty, Reads env t ty ∧ ∃ mid, (check ty x).valid s mid ∧
        pass check (push env x) ts xs mid = .ok dst := by
  simp only [pass,← instantiated,← Stage.accepts]
  cases instantiate env t with
  | none => simp
  | some ty =>
    simp only [Option.some.injEq,bind_ok]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,eq,h⟩ => eq.symm ▸ h⟩

-- spec: core.check.join core.check.loop
theorem passed (env : Env) (ts : List Template) (xs : List Term) (s dst : S) :
    pass check env ts xs s = .ok dst ↔ Passes check env ts xs s dst := by
  constructor
  · induction ts generalizing env xs s with
    | nil =>
      cases xs <;> intro h <;> cases h; exact .done
    | cons t ts ih =>
      cases xs with
      | nil => intro h; cases h
      | cons x xs =>
        rw [cons]
        rintro ⟨ty,a,mid,b,rest⟩
        exact .next a b (ih _ _ _ rest)
  · intro h
    induction h with
    | done => rfl
    | next a b _ ih => exact (cons ..).mpr ⟨_,a,_,b,ih⟩

-- spec: core.check.join core.check.loop
def stage (env : Env) (ts : List Template) (xs : List Term) : Stage S S Unit :=
  Stage.ofDecision (pass check env ts xs) (Passes check env ts xs) (passed check env ts xs)

-- spec: core.check.join core.check.loop
theorem size (h : Passes check env ts xs s dst) : xs.length = ts.length := by
  induction h with
  | done => rfl
  | next _ _ _ ih => rw [List.length_cons,List.length_cons,ih]

-- spec: core.check.join core.check.loop
theorem at_index (h : Passes check env ts xs s dst) {i : Nat} (m : ts[i]? = some t) :
    ∃ ty x a b, xs[i]? = some x ∧
      Reads ⟨env.contents,env.earlier ++ xs.take i⟩ t ty ∧ (check ty x).valid a b := by
  induction h generalizing i with
  | done => simp at m
  | next r ok _ ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at m
      cases m
      rw [List.take_zero,List.append_nil]
      exact ⟨_,_,_,_,rfl,r,ok⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at m
      simpa only [push,List.getElem?_cons_succ,List.take_succ_cons,List.append_assoc,
        List.singleton_append] using ih m

end Reference.Validity.JoinArguments
