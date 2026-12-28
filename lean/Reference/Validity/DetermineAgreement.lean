import Reference.Validity.DetermineInputs

/-! Check all readings against the first in the fixed signature
order. A hole report records whether the equality of two logical terms
has been established at this call. Type identities are already unified.
Changing the report may affect acceptance but cannot change the chosen
representative of a success. -/
namespace Reference.Validity.DetermineAgreement
open DetermineTree DetermineInputs PermissionInput

-- spec: fn.contract.determined
abbrev Holes := Nat → Nat → Bool

-- spec: fn.contract.determined
def Met (proof : Holes) (p : Key) (later first : Nat) :=
  later = first ∨ ∃ n, p = .logical n ∧ proof later first = true

-- spec: fn.contract.determined
def agrees (proof : Holes) (p : Key) (later first : Nat) :=
  decide (later = first) || match p with
    | .type _ => false
    | .logical _ => proof later first

-- spec: fn.contract.determined
theorem agreed (proof : Holes) (p : Key) (t v : Nat) :
    agrees proof p t v = true ↔ Met proof p t v := by
  cases p <;> simp [agrees,Met]

-- spec: fn.contract.determined
def Chosen (proof : Holes) (c : Call) (p : Key) (v : Nat) :=
  ∃ rest, Sources (slot c p) (v :: rest) ∧ ∀ t ∈ rest, Met proof p t v

-- spec: fn.contract.determined
def choose (proof : Holes) (c : Call) (p : Key) : Except Unit Nat := do
  match ← collect (slot c p) with
  | [] => .error ()
  | v :: rest =>
    if rest.all (fun t => agrees proof p t v) then .ok v else .error ()

-- spec: fn.contract.determined
theorem chosen (proof : Holes) (c : Call) (p : Key) (v : Nat) :
    choose proof c p = .ok v ↔ Chosen proof c p v := by
  rw [choose,bind_ok]
  simp only [collected]
  constructor
  · rintro ⟨_|⟨a,xs⟩,h,e⟩
    · cases e
    · simp only [guard_success,Except.ok.injEq,List.all_eq_true,agreed] at e
      cases e.2
      exact ⟨xs,h,e.1⟩
  · rintro ⟨xs,h,all⟩
    exact ⟨_,h,by simp only [guard_success,List.all_eq_true,agreed]; exact ⟨all,trivial⟩⟩

-- spec: fn.contract.determined
def stage (proof : Holes) (c : Call) :=
  Stage.ofDecision (choose proof c) (Chosen proof c) (chosen proof c)

variable {proof other : Holes} {c : Call} {p : Key} {v w : Nat}

-- spec: fn.contract.determined
theorem same (a : Chosen proof c p v) (b : Chosen other c p w) : v = w := by
  obtain ⟨_,x,_⟩ := a
  obtain ⟨_,y,_⟩ := b
  have eq := ((collected ..).mpr x).symm.trans ((collected ..).mpr y)
  cases eq; rfl

-- spec: fn.contract.determined
theorem every (h : Chosen proof c p v) :
    (∀ t ∈ c.written p, Met proof p t v) ∧
    (∀ t ∈ ordinary c p, Met proof p t v) ∧
      ∀ t ∈ fromHash c p, Met proof p t v := by
  obtain ⟨xs,h,all⟩ := h
  have each : ∀ t ∈ v :: xs, Met proof p t v :=
    List.forall_mem_cons.mpr ⟨.inl rfl,all⟩
  obtain ⟨inputs,written,_⟩ := all_passed h
  exact ⟨fun t m => each t (written t m),
    fun t m => each t (inputs t (List.mem_append.mpr (.inl m))),
    fun t m => each t (inputs t (List.mem_append.mpr (.inr m)))⟩

-- spec: fn.contract.determined
theorem type_fixed (h : Chosen proof c (.type i) v) (t : Nat)
    (m : t ∈ fromHash c (.type i)) : t = v := by
  rcases (every h).2.2 t m with e | ⟨_,bad,_⟩
  · exact e
  · cases bad

-- spec: fn.contract.determined
theorem semantic {V : Type} (value : Nat → V)
    (sound : ∀ a b, proof a b = true → value a = value b)
    (h : Chosen proof c (.logical i) v) (t : Nat)
    (m : t ∈ c.written (.logical i) ∨ t ∈ ordinary c (.logical i) ∨
      t ∈ fromHash c (.logical i)) : value t = value v := by
  obtain ⟨x,y,z⟩ := every h
  rcases m.elim (x t) (fun n => n.elim (y t) (z t)) with eq | ⟨_,_,e⟩
  · exact congrArg value eq
  · exact sound t v e

end Reference.Validity.DetermineAgreement
