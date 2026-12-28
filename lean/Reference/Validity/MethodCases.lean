import Reference.Validity.MethodInstance
import Reference.Validity.MethodReuse
import Reference.Validity.DefaultCases
import Reference.Validity.OverrideCases
import Reference.Validity.CycleCases

/-! Resolved examples. Keys 0 and 1 are logical defaults, key 2
is required and key 3 has a runtime default. The body judgment
recognizes the declared goal and the abstract member environment. -/
namespace Reference.Validity.MethodCases
open MethodDefault MethodSchedule MethodInstance SignatureSchedule EquationPattern

-- spec: gen.trait.default
def template : Definition :=
  ⟨.logical,⟨0,[.slot 0],[.leaf (.name 8)]⟩,DefaultCases.definition⟩

-- spec: gen.trait.default
def runtime : Definition := {template with kind := .runtime,declared.key := 3}

-- spec: gen.trait.default
def library : Library
  | 0 => some template
  | 3 => some runtime
  | _ => none

-- spec: gen.trait.default
def body : Stage Obligation Unit Unit :=
  let s := Expr.leaf (.localId 42)
  CheckedCases.gate fun j =>
    decide (j.context.selfType = s ∧ j.context.bounds = [s] ∧
      j.target.contract = [s] ∧ j.target.laws = [.leaf (.name 8)] ∧
      j.context.members.map (·.key) = [3] ∧
      j.context.members.flatMap (·.contract) = [s] ∧
      j.context.members.flatMap (·.laws) = [.app (.leaf (.name 5)) s] ∧
      j.context.body = .app (.leaf (.name 3)) s)

-- spec: gen.trait.default
def initial := start (A := Unit) library [2,0,3,0,2]

-- spec: gen.trait.default
def completed := save (save initial (.runtime 3) (some ())) (.logical 0) (some ())

-- spec: gen.trait.default
theorem schedule :
    initial.todo = [.logical 0,.runtime 3,.logical 0] ∧
    fire [] (run body library) (.runtime 3) initial =
      .advance (save initial (.runtime 3) (some ())) ∧
    fire [] (run body library) (.logical 0) (save initial (.runtime 3) (some ())) =
      .advance completed ∧
    completed.todo = [] ∧ fire [] (run body library) (.logical 0) completed = .blocked :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.default
theorem no_methods (d : Library) :
    (start (A := Unit) d []).todo = [] ∧ check body none = .ok none := ⟨rfl,rfl⟩

-- spec: gen.trait.default
theorem required :
    check body (library 2) = .ok none ∧
    OverrideMember.check (OverrideCases.ordinaryBody OverrideCases.logical 0)
      OverrideCases.logical none none = .error .missing := ⟨rfl,rfl⟩

-- spec: gen.trait.default
theorem goal :
    check body (some template) = .ok (some ()) ∧
    check body (some runtime) = .ok (some ()) ∧
    check body (some {template with declared.contract := []}) = .error () ∧
    check body (some {template with scope.members := []}) = .error () ∧
    check body (some {template with scope.body := .leaf (.number 1)}) = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.default
def atType (i : Nat) : Inherited Unit :=
  let x := Expr.leaf (.typeName i)
  ⟨⟨0,[i]⟩,.logical,⟨0,[x],[.leaf (.name 8)]⟩,.app (.leaf (.name 3)) x,()⟩

-- spec: gen.trait.default logic.unfold.defaults
theorem receivers (i : Nat) :
    inheritAt completed.saved 0 [i] (.leaf (.typeName i)) template = .ok (atType i) ∧
    inheritAt initial.saved 0 [i] (.leaf (.typeName i)) template = .error () ∧
    DefaultAccess.owner (.inherited 0) = none := ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.default
theorem repeated (x : Expr) :
    DefaultBody.instantiate x (.app (.slot 0) (.app (.leaf (.localId 42)) (.slot 0))) =
      .app x (.app (.leaf (.localId 42)) x) := rfl

-- spec: gen.trait.default core.check.generic-logic
theorem wrapper :
    MethodReuse.review library LawCases.ordinary completed.saved LawCases.law = .ok true ∧
    MethodReuse.review library LawCases.ordinary initial.saved LawCases.law = .error () ∧
    MethodReuse.review library LawCases.ordinary (save initial (.logical 0) none).saved
      LawCases.law = .error () := ⟨rfl,rfl,rfl⟩

end Reference.Validity.MethodCases
