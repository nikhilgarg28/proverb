import Reference.Validity.RootEffects

/-! The root check on a launch of a well-typed job. The job includes all its captures. The external decision to start a thread, including any fresh handle, is an input. The root check cannot lose a job on failure or choose which scheduler outcome occurs. -/
namespace Reference.Validity.RootLaunch
open RootKind RootDuplicate

-- spec: perm.root.spawn
structure Request (J : Type) where
  job : J
  borrowed : List Kind
  provided : Option Nat

-- spec: perm.root.spawn
inductive Result (J : Type) where
  | started (handle : Nat) (child : J)
  | failed (returned : J)

variable {J : Type}

-- spec: perm.root.spawn
inductive Valid : Request J → Result J → Prop where
  | starts {id : Nat} : Kind.spawn ∈ b → Valid ⟨j,b,some id⟩ (.started id j)
  | fails : Kind.spawn ∈ b → Valid ⟨j,b,none⟩ (.failed j)

-- spec: perm.root.spawn
def check (r : Request J) : Except Unit (Result J) := do
  let _ ← RootPower.check ⟨.start,r.borrowed,[]⟩
  return match r.provided with
    | some id => .started id r.job
    | none => .failed r.job

-- spec: perm.root.spawn
theorem checked (r : Request J) (o : Result J) : check r = .ok o ↔ Valid r o := by
  obtain ⟨j,b,answer⟩ := r
  simp only [check,bind_ok,RootPower.checked,RootPower.Valid,RootPower.Authorized]
  constructor
  · rintro ⟨_,⟨h,rfl⟩,returned⟩
    cases answer <;> cases returned
    · exact .fails h
    · exact .starts h
  · intro h
    cases h with
    | starts ok | fails ok => exact ⟨_,⟨ok,rfl⟩,rfl⟩

-- spec: perm.root.spawn
def stage (J : Type) := Stage.ofDecision (check (J := J)) Valid checked

-- spec: perm.root.spawn
theorem authorized (r : Request J) : (∃ o, Valid r o) ↔ Kind.spawn ∈ r.borrowed := by
  constructor
  · rintro ⟨_,h⟩
    cases h with
    | starts p | fails p => exact p
  · obtain ⟨j,b,_|i⟩ := r
    · exact fun p => ⟨_,.fails p⟩
    · exact fun p => ⟨_,.starts p⟩

-- spec: perm.root.spawn
theorem missing (r : Request J) : (stage J).check r = .error () ↔ Kind.spawn ∉ r.borrowed := by
  rw [Stage.errors]
  exact not_congr (authorized r)

-- spec: perm.root.spawn
theorem retains (r : Request J) (o : Result J) (valid : Valid r o) :
    (match o with
      | .started id child => r.provided = some id ∧ child = r.job
      | .failed returned => r.provided = none ∧ returned = r.job) := by
  cases valid <;> exact ⟨rfl,rfl⟩

-- spec: perm.root.spawn perm.root.duplicate
theorem fork (s : Store) (i : Nat) (k : Kind) (a : s[i]? = some (.root k))
    (launch : Token.root .spawn ∈ s) (id : Nat) :
    let job : Store := [.root k]
    RootDuplicate.stage.check ⟨s,i,.duplicateMut⟩ = .ok ⟨s ++ job,s.length,k⟩ ∧
    (stage Store).check ⟨job,RootEffects.borrowed s,some id⟩ = .ok (.started id job) ∧
    (stage Store).check ⟨job,RootEffects.borrowed s,none⟩ = .ok (.failed job) ∧
    ∀ root, .root root ∈ job → Token.root root ∈ s := by
  have p := (RootEffects.lent ..).mpr launch
  refine ⟨accepts a,(Stage.accepts ..).mpr (.starts p),(Stage.accepts ..).mpr (.fails p),?_⟩
  intro root m
  have eq := List.mem_singleton.mp m
  exact eq.symm ▸ List.mem_of_getElem? a

end Reference.Validity.RootLaunch
