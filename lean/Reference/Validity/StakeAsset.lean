import Reference.Validity.StakeCertificate

/-! Logical Asset values, outside the defining module. The carrier is the
resolved charter identity, including generic arguments. Passing a value
covers assignment, parameter binding, result binding and storage in a
wrapper. The only observation of two values is equality. -/
namespace Reference.Validity.StakeAsset
-- spec: perm.asset
structure Classes where
  logical : Nat → Bool
  charter : Nat → Bool

-- spec: perm.asset
structure Asset where
  carrier : Nat
  name : Nat
  deriving DecidableEq

-- spec: perm.asset
inductive Request where
  | type (c : Nat)
  | pass (expected : Nat) (v : Asset)
  | equal (a b : Asset)
  | field (a : Asset)
  | invent (c n : Nat)
  | other

-- spec: perm.asset
inductive Result where
  | logical (c : Nat)
  | asset (v : Asset)
  | truth (b : Bool)
  deriving DecidableEq

variable (env : Classes)

-- spec: perm.asset perm.charter
def Eligible (c : Nat) := env.logical c = true ∧ env.charter c = true

-- spec: perm.asset
inductive Valid : Request → Result → Prop where
  | type : Eligible env c → Valid (.type c) (.logical c)
  | pass : Eligible env c → Valid (.pass c ⟨c,n⟩) (.asset ⟨c,n⟩)
  | same : Eligible env c → Valid (.equal ⟨c,n⟩ ⟨c,n⟩) (.truth true)
  | diff : Eligible env c → i ≠ j → Valid (.equal ⟨c,i⟩ ⟨c,j⟩) (.truth false)

-- spec: perm.asset
def check : Request → Except Unit Result
  | .type c => if env.logical c && env.charter c then .ok (.logical c) else .error ()
  | .pass c a =>
    if env.logical c ∧ env.charter c ∧ c = a.carrier then .ok (.asset a) else .error ()
  | .equal a b =>
    if env.logical a.carrier ∧ env.charter a.carrier ∧ a.carrier = b.carrier then
      .ok (.truth (decide (a.name = b.name)))
    else .error ()
  | _ => .error ()

-- spec: perm.asset
theorem checked (req : Request) (out : Result) : check env req = .ok out ↔ Valid env req out := by
  constructor
  · rcases req with c|⟨c,⟨d,n⟩⟩|⟨⟨c,i⟩,⟨d,j⟩⟩|_|⟨_,_⟩|_ <;>
      simp only [check,guard_success,Bool.and_eq_true,Except.ok.injEq]
    · rintro ⟨h,rfl⟩; exact .type h
    · rintro ⟨⟨l,t,rfl⟩,rfl⟩; exact .pass ⟨l,t⟩
    · rintro ⟨⟨l,t,rfl⟩,rfl⟩
      by_cases same : i = j
      · subst j; simp; exact .same ⟨l,t⟩
      · simp [same]; exact .diff ⟨l,t⟩ same
    all_goals intro h; cases h
  · intro h
    cases h with
    | type ok | pass ok | same ok => simp [check,ok.1,ok.2]
    | diff ok neq => simp [check,ok.1,ok.2,neq]

-- spec: perm.asset
def stage := Stage.ofDecision (check env) (Valid env) (checked env)

-- spec: perm.asset perm.charter
theorem formed (c : Nat) :
    (stage env).check (.type c) = .ok (.logical c) ↔ Eligible env c := by
  rw [Stage.accepts]; exact ⟨fun h => by cases h; assumption,.type⟩

-- spec: perm.asset perm.charter
theorem preserved (ok : Eligible env v.carrier) :
    (stage env).check (.pass v.carrier v) = .ok (.asset v) := by
  cases v; exact (Stage.accepts ..).mpr (.pass ok)

-- spec: perm.asset
theorem unchanged (h : Valid env req (.asset a)) :
    req = .pass a.carrier a ∧ Eligible env a.carrier := by
  cases h with
  | pass ok => exact ⟨rfl,ok⟩

-- spec: perm.asset perm.charter
theorem mismatch (a : Asset) (bad : c ≠ a.carrier) :
    (stage env).check (.pass c a) = .error () := by
  rw [Stage.errors]; rintro ⟨_,h⟩; cases h; exact bad rfl

-- spec: perm.asset
theorem sealed (v : Asset) (k n : Nat) :
    (stage env).check (.field v) = .error () ∧
    (stage env).check (.invent k n) = .error () ∧
    (stage env).check .other = .error () := by
  repeat' first | constructor | rw [Stage.errors]; rintro ⟨_,h⟩; cases h

end Reference.Validity.StakeAsset
