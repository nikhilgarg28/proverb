import Reference.Validity.MemberAccess
import Reference.Validity.DefaultCases
import Reference.Validity.OverrideCases

/-! The call boundary of the default contract fixtures. Two different
results satisfy an unconstrained signature. A recursive use of identity
forwards the same postcondition even through a bound. For the opening
fixtures both implementation blocks have the same canonical receiver. -/
namespace Reference.Validity.MemberExamples
open MemberKnowledge SignatureEntry EquationPattern
open NameCases (root)
open DefaultCases (member logicFn)
open DependencyCases (before owner)
open BodyCases (decl)

-- spec: gen.trait.default.contract
def site (r : Route) : Call :=
  ⟨.logical,[],r,⟨.leaf (.typeName 2),[]⟩,3,true,true,
    some (logicFn (EquationCases.binary 1 (.slot 0) (.slot 0)))⟩

-- spec: gen.trait.default.contract
def supplied := site (.supplied (decl root 2 (some 55)) [])

-- spec: gen.trait.default.contract logic.unfold.defaults
theorem from_trait :
    inspect (.member (decl root 2 (some 55))) .development
      (site (.supplied (decl root 1 none) [])) .explicit =
      .ok ⟨[],some before⟩ := rfl

-- spec: gen.trait.default.contract logic.unfold.defaults
theorem from_inherent :
    inspect member .development supplied .explicit = .ok ⟨[],some before⟩ ∧
    inspect member .development supplied .ordinary = .ok ⟨[],none⟩ ∧
    inspect member .development {supplied with code := none} .explicit = .error () ∧
    inspect member .development {supplied with kind := .runtime} .explicit = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.default.contract logic.unfold.defaults
theorem cannot :
    inspect (.free root) .development supplied .explicit = .error () ∧
    inspect member .development (site (.inherited 3)) .explicit = .error () ∧
    inspect member (.release owner) (site .bound) .explicit = .error () ∧
    inspect member .development {supplied with visible := false} .explicit = .error () ∧
    inspect member .development {supplied with coherent := false} .explicit = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.default.contract
def same : Expr := .app (.app (.leaf (.name 4)) (.leaf (.localId 0))) (.leaf (.localId 1))

-- spec: gen.trait.default.contract
def identity : List Entry :=
  [⟨⟨.parameter 0,.leaf (.typeName 1)⟩,[]⟩,⟨⟨.output 1,.leaf (.typeName 1)⟩,[]⟩,
    ⟨⟨.gives,same⟩,[]⟩]

-- spec: gen.trait.default.contract
def useIdentity (r : Route) : Call :=
  {site r with kind := .runtime,declaration := identity,code := none}

-- spec: gen.trait.default.contract
def Facts (out : Knowledge) (holds : Expr → Prop) :=
  ∀ b ∈ out.signature, b.position = .gives ∨ b.position = .logicalResult → holds b.type

-- spec: gen.trait.default.contract gen.trait.contract.restate
theorem forwards :
    let out := Knowledge.mk [⟨.parameter 0,.leaf (.typeName 1)⟩,
        ⟨.output 1,.leaf (.typeName 1)⟩,⟨.gives,same⟩] none
    inspect (.traitDefault root) .development (useIdentity .bound) .ordinary = .ok out ∧
    inspect (.free root) .development (useIdentity .bound) .ordinary = .ok out ∧
    inspect (.free root) .development (useIdentity (.inherited 3)) .ordinary = .ok out ∧
    ∀ holds, Facts out holds → holds same := by
  refine ⟨rfl,rfl,rfl,fun holds facts => ?_⟩
  exact facts ⟨.gives,same⟩ (by simp) (.inl rfl)

-- spec: gen.trait.default.contract
theorem unconstrained :
    let c := {site (.inherited 3) with
      kind := .runtime
      declaration := OverrideCases.runtime.fields
      code := none}
    let out := Knowledge.mk [⟨.output 0,OverrideCases.u32⟩] none
    inspect (.free root) .development c .ordinary = .ok out ∧
    (∀ holds, Facts out holds) ∧
    ∃ n : UInt32, Facts out (fun _ => n = 0) ∧ n ≠ 0 := by
  have any : ∀ holds, Facts ⟨[⟨.output 0,OverrideCases.u32⟩],none⟩ holds := by simp [Facts]
  exact ⟨rfl,any,1,any _,by decide⟩

-- spec: gen.trait.default.contract
theorem wrong_fact :
    let result := Expr.app (.app (.leaf (.form 1)) (.leaf (.localId 0))) (.leaf (.localId 0))
    let c := {site .bound with declaration := OverrideCases.reflexive.fields}
    let out := Knowledge.mk [⟨.parameter 0,OverrideCases.natTy⟩,⟨.logicalResult,result⟩] none
    inspect (.traitDefault root) .development c .ordinary = .ok out ∧
    ∃ n : Nat, Facts out (fun t => t = result ∧ n = n) ∧ n ≠ n + 1 := by
  refine ⟨rfl,0,?_,by decide⟩
  simp [Facts]

end Reference.Validity.MemberExamples
