import Reference.Validity.ClosureBinders
import Reference.Validity.ClosureEscape

/-! Each call starts with the unspecialized binders. The ordinary
generic checker supplies well-kinded substitutions satisfying the
method bounds. The retained component is the closure's key support,
separate from the temporary substitution for this invocation. -/
namespace Reference.Validity.ClosureCallers
open ClosureBinders ClosureMentions ClosureEscape
open EquationPattern (Expr)

-- spec: fn.closure.generics
abbrev Substitution := List (Nat × Expr)

-- spec: fn.closure.generics
structure Call where
  retained : List Nat
  actual : Substitution

-- spec: fn.closure.generics
abbrev Satisfies := List Formal → List Expr → Bool

-- spec: fn.closure.generics
inductive Instantiates : List Binding → List Expr → Substitution → Prop where
  | nil : Instantiates [] [] []
  | cons : Instantiates bs xs σ → Instantiates ((i,f)::bs) (x::xs) ((i,x)::σ)

-- spec: fn.closure.generics
theorem substitution (bs : List Binding) (xs : List Expr) (σ : Substitution) :
    Instantiates bs xs σ ↔ bs.length = xs.length ∧ σ = (bs.map Prod.fst).zip xs := by
  constructor
  · intro h; induction h with
    | nil => exact ⟨rfl,rfl⟩
    | cons _ ih =>
      simp only [List.length_cons,List.map_cons,List.zip_cons_cons,ih.2]
      exact ⟨congrArg Nat.succ ih.1,trivial⟩
  · rintro ⟨len,rfl⟩
    induction bs generalizing xs with
    | nil => cases xs with
      | nil => exact .nil
      | cons => cases len
    | cons b bs ih =>
      cases xs with
      | nil => cases len
      | cons x xs => exact .cons (ih _ (Nat.succ.inj len))

-- spec: fn.closure.generics
def Valid (p : Satisfies) (bs : List Binding) (ks : List Nat) (xs : List Expr) (out : Call) :=
  p (bs.map Prod.snd) xs = true ∧ Instantiates bs xs out.actual ∧ out.retained = ks

-- spec: fn.closure.generics
def invoke (p : Satisfies) (bs : List Binding) (ks : List Nat) (xs : List Expr) :
    Except Unit Call :=
  if bs.length = xs.length ∧ p (bs.map Prod.snd) xs then
    .ok ⟨ks,(bs.map Prod.fst).zip xs⟩
  else .error ()

-- spec: fn.closure.generics
theorem invoked (p : Satisfies) (bs : List Binding) (ks : List Nat) (xs : List Expr) (out : Call) :
    invoke p bs ks xs = .ok out ↔ Valid p bs ks xs out := by
  rcases out with ⟨a,b⟩
  simp only [invoke,Valid,substitution]
  split
  · rename_i ok
    exact ⟨by intro h; cases h; exact ⟨ok.2,⟨ok.1,rfl⟩,rfl⟩,by rintro ⟨_,⟨_,rfl⟩,rfl⟩; rfl⟩
  · rename_i bad
    exact iff_of_false (by intro h; cases h) (fun h => bad ⟨h.2.1.1,h.1⟩)

-- spec: fn.closure.generics
def stage (p : Satisfies) (bs : List Binding) (ks : List Nat) :=
  Stage.ofDecision (invoke p bs ks) (Valid p bs ks) (invoked p bs ks)

-- spec: fn.closure.generics
theorem fresh (declaration : Aligned fs ns bs) (first : Valid p bs ks xs c)
    (second : Valid p bs c.retained ys d) :
    c.actual = (ns.map Written.id).zip xs ∧ d.actual = (ns.map Written.id).zip ys ∧
    d.retained = ks ∧ p fs xs = true ∧ p fs ys = true := by
  obtain ⟨namesEq,fsEq,_⟩ := order declaration
  have a := first.1
  have b := second.1
  rw [fsEq] at a b
  rw [← namesEq]
  exact ⟨((substitution ..).mp first.2.1).2,((substitution ..).mp second.2.1).2,
    second.2.2.trans first.2.2,a,b⟩

-- spec: fn.closure.generics fn.closure.needs.about
theorem method_name (decl : Aligned fs ns bs) (i : Nat) (m : i ∈ ns.map Written.id)
    (s : Scope) (cs : List Nat) :
    includeKeys (extend s bs .needType) cs [.ref (.generic i)] = .ok cs := by
  apply (included ..).mpr
  have a := (available decl s .needType i).mpr (.inl m)
  cases a with
  | generic h => exact ⟨[],.both (.generic h) .closed,(List.append_nil cs).symm⟩

-- spec: fn.closure.generics fn.closure.needs.about ops.using.key
theorem no_escape (ok : Includes (extend s bs .needType) cs xs ks)
    (run : Valid p bs ks actual c) (k : Nat) :
    k ∈ c.retained ↔ k ∈ cs ∨ ∃ x ∈ xs, Name.key k ∈ names x := by
  rw [run.2.2]; exact carries ok k

end Reference.Validity.ClosureCallers
