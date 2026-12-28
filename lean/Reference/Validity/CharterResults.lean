import Reference.Validity.ContractOutputs
import Reference.Validity.Traversal

/-! A named, omitted or discarded proof result can still supply
the same fact to a later charter call. The propositions are interned
after specialization. An explicit proof is already synthesized, and
a hole here has exhausted the other proof strategies. -/
namespace Reference.Validity.CharterResults
open ContractList ContractColumns ContractOutputs

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem learned {decl : Signature Output} {target : Dispatch} {env dst : List Local}
    {bindings : Args Nat} (ok : (ContractOutputs.pipeline decl target env).check bindings = .ok dst)
    (p : Nat) : Known dst p ↔ Output.fact p ∈ decl.map Prod.snd ∨ Known env p := by
  obtain ⟨xs,bound,entered⟩ := (returned ..).mp ok
  rw [facts entered,← bound.1,List.mem_map]
  constructor
  · rintro (⟨n,m⟩|prior)
    · exact .inl ⟨_,m,rfl⟩
    · exact .inr prior
  · rintro (⟨⟨o,n⟩,m,eq⟩|prior)
    · change o = .fact p at eq
      subst o; exact .inl ⟨n,m⟩
    · exact .inr prior

-- spec: perm.charter
inductive Source where
  | written (proposition : Nat)
  | implicitProof
  | value

-- spec: perm.charter
def Valid (env : List Local) (goal : Nat) : Source → Nat → Prop
  | .written p, out => p = goal ∧ p = out
  | .implicitProof, out => Known env goal ∧ goal = out
  | .value, _ => False

-- spec: perm.charter
def test (p : Nat) : Local → Bool
  | (.fact q,_) => decide (q = p)
  | _ => false

-- spec: perm.charter
theorem known (env : List Local) (p : Nat) : env.any (test p) = true ↔ Known env p := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨(_|⟨a,t⟩),n⟩,m,h⟩
    · simp only [test,decide_eq_true_eq] at h
      subst p; exact ⟨n,m⟩
    · cases h
  · exact fun ⟨n,m⟩ => ⟨_,m,by simp [test]⟩

variable (env : List Local) (goal : Nat)

-- spec: perm.charter
def check : Source → Except Unit Nat
  | .written p => if p = goal then .ok p else .error ()
  | .implicitProof => if env.any (test goal) then .ok goal else .error ()
  | .value => .error ()

-- spec: perm.charter
theorem checked (x : Source) (out : Nat) : check env goal x = .ok out ↔ Valid env goal x out := by
  cases x <;> simp only [check,guard_success,Valid,known,Except.ok.injEq,reduceCtorEq]

-- spec: perm.charter
def stage := Stage.ofDecision (check env goal) (Valid env goal) (checked env goal)

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem replay {decl : Signature Output} {target : Dispatch} {dst : List Local}
    {bindings : Args Nat} (ok : (ContractOutputs.pipeline decl target env).check bindings = .ok dst) :
    (stage dst goal).check .implicitProof = .ok goal ↔
      Output.fact goal ∈ decl.map Prod.snd ∨ Known env goal := by
  rw [Stage.accepts,← learned ok]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

-- spec: perm.charter
theorem mismatch (bad : p ≠ goal) : (stage env goal).check (.written p) = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,h⟩ => bad h.1

end Reference.Validity.CharterResults
