import Reference.Validity.DetermineCases

/-! Typed projections for associated types, operators and defaults.
A hidden operand may be substituted after a choice, but is never
recovered by inversion of a non-injective operation. -/
namespace Reference.Validity.DetermineTypes
open DetermineTree DetermineInputs DetermineSignature DetermineCases

-- spec: fn.contract.determined
def need (p : A) : Term A := .hidden (.associated 1) (.generic p)

-- spec: fn.contract.determined
def drain (written : Option Nat) : Call :=
  { simple [.hidden (.associated 0) (.generic (.type 0,9))]
      [.omitted (need (.type 0))] with written := fun _ => written }

-- spec: fn.contract.determined
theorem tape : (stage noHoles).check (drain (some 6)) =
    .ok ⟨[need (.type 0,6)],[]⟩ := rfl

-- spec: fn.contract.determined
theorem no_source : (stage noHoles).check (drain none) = .error () := rfl

-- spec: fn.contract.determined
theorem allocator :
    (stage noHoles).check (simple [.app (.fixed 3) (.generic (.logical 0,8)),
      .app (.fixed 4) (.generic (.type 0,2))] [.omitted (need (.type 0))]) =
      .ok ⟨[need (.type 0,2)],[]⟩ := rfl

-- spec: fn.contract.determined
def exempt (p : A) : Term A := .hidden (.operator 1) (.generic p)

-- spec: fn.contract.determined
def double (w d : Option Nat) : Call :=
  { simple [.fixed 32] [.omitted (need (.type 0)),.omitted (exempt (.type 0))]
      [.ref (.slot 3)] with written := fun _ => w, fallback := fun _ => d }

-- spec: fn.contract.determined
def twice (v : Nat) : Output :=
  ⟨[need (.type 0,v),exempt (.type 0,v)],[.ref (.slot 3)]⟩

-- spec: fn.contract.determined
theorem defaults :
    (stage noHoles).check (double none (some 0)) = .ok (twice 0) ∧
    (stage noHoles).check (double (some 1) (some 0)) = .ok (twice 1) := ⟨rfl,rfl⟩

-- spec: fn.contract.determined
theorem assurance :
    (stage noHoles).check (double (some 0) none) = .ok (twice 0) ∧
    (stage noHoles).check (double (some 1) none) = .ok (twice 1) := ⟨rfl,rfl⟩

-- spec: fn.contract.determined
theorem missing : (stage noHoles).check (double none none) = .error () := rfl

-- spec: fn.contract.determined
theorem unification : (stage (fun _ _ => true)).check
    { drain (some 6) with needs := [.passed (.generic (.type 0,7))] } = .error () := rfl

-- spec: fn.contract.determined
theorem hidden : (stage noHoles).check (simple [exempt (.logical 0,9)]
    [.passed (exempt (.logical 0,9))]) = .error () := rfl

-- spec: fn.contract.determined
theorem conflict : (stage noHoles).check (simple []
    [.passed (cell (.logical 0,2)),.passed (cell (.logical 0,4))]) = .error () := rfl

end Reference.Validity.DetermineTypes
