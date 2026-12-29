import Reference.Validity.StakeAsset

/-! Each charter can rename its hidden keys independently. Include
ill-typed requests. No client branch, including rejection, can depend on
the representation of a key. Public type identities do not change. -/
namespace Reference.Validity.StakeRename
open StakeAsset StakeStore
open StakeCertificate (Permitted)

-- spec: perm.asset
abbrev Map := Nat → Nat → Nat

-- spec: perm.asset
def rename (f : Map) (v : Asset) : Asset := ⟨v.carrier,f v.carrier v.name⟩

-- spec: perm.asset
def input (f : Map) : Request → Request
  | .pass c a => .pass c (rename f a)
  | .equal a b => .equal (rename f a) (rename f b)
  | .field a => .field (rename f a)
  | op => op

-- spec: perm.asset
def output (f : Map) : Result → Result
  | .asset a => .asset (rename f a)
  | v => v

-- spec: perm.asset
theorem opaque_key (env : Classes) (f : Map) (inj : ∀ c, Function.Injective (f c)) (q : Request) :
    check env (input f q) = (check env q).map (output f) := by
  rcases q with c|⟨c,⟨d,n⟩⟩|⟨⟨c,i⟩,⟨d,j⟩⟩|_|⟨_,_⟩|_ <;>
    simp only [input,rename,check]
  all_goals try rfl
  all_goals split <;> try rfl
  rename_i ok
  have eq : c = d := ok.2.2
  subst d
  simp [(inj c).eq_iff,Except.map,output]

-- spec: perm.asset
theorem overlap (a : Asset) (b : Asset) (ok : a.carrier ≠ b.carrier) :
    ∀ f, rename f a ≠ rename f b :=
  by intro f h; have same := congrArg Asset.carrier h; exact ok same

-- spec: perm.asset
structure Key (c : Nat) where
  asset : Asset
  bound : asset.carrier = c

-- spec: perm.asset
theorem wrap (env : Classes) (ok : Eligible env c) (n : Nat) :
    let key : Key c := ⟨⟨c,n⟩,rfl⟩
    (stage env).check (.pass c key.asset) = .ok (.asset ⟨c,n⟩) ∧
    (stage env).check (.equal key.asset ⟨c,n⟩) = .ok (.truth true) :=
  ⟨preserved env (v := ⟨c,n⟩) ok,(Stage.accepts ..).mpr (.same ok)⟩

-- spec: perm.asset
theorem missing (env : Classes) (h : env.charter c = false) :
    (stage env).check (.type c) = .error () := by
  rw [Stage.errors]; rintro ⟨_,v⟩
  cases v with
  | type ok => have := ok.2; rw [h] at this; cases this

-- spec: perm.asset perm.rules
theorem runtime (env : Classes) (h : env.logical c = false) :
    (stage env).check (.type c) = .error () := by
  rw [Stage.errors]; rintro ⟨_,v⟩
  cases v with
  | type ok => have := ok.1; rw [h] at this; cases this

variable {R : Type} [Proverb.Charter R]

-- spec: perm.asset perm.rules
theorem twice (s : State R) (v : R) (h : Proverb.Charter.valid v) :
    let after := issue s v
    Permitted s (.create v) ⟨after,.created s.next v⟩ ∧
    Permitted after (.create v) ⟨issue after v,.created after.next v⟩ ∧
    s.next ≠ after.next :=
  ⟨⟨_,.create,h⟩,⟨_,.create,h⟩,Nat.ne_of_lt (Nat.lt_succ_self _)⟩

-- spec: perm.asset perm.rules
theorem distinct (env : Classes) (ok : Eligible env c) (s : State R)
    (v : R) (h : Proverb.Charter.valid v) :
    let first : Asset := ⟨c,s.next⟩
    let other : Key c := ⟨⟨c,(issue s v).next⟩,rfl⟩
    (stage env).check (.equal other.asset first) = .ok (.truth false) :=
  (Stage.accepts ..).mpr (.diff ok (twice s v h).2.2.symm)

-- spec: perm.asset perm.rules
theorem cannot_swap (s : State R) (v : R) (ok : Proverb.Charter.valid v) :
    ¬ ∃ next, Permitted (issue s v) (.create v) ⟨next,.created s.next v⟩ := by
  rintro ⟨next,bad⟩
  have eq := congrArg StakePlan.Outcome.value (StakeCertificate.unique bad (twice s v ok).2.1)
  exact (twice s v ok).2.2 (StakePlan.Result.created.inj eq).1

end Reference.Validity.StakeRename
