import Reference.Validity.SealAgreement
import Reference.Validity.ScopeTupleLaw

/-! The five roots in the general and threads tables. Further resolved roots are abstract. A declaration identity comes from the trusted table, never a client's spelling. The old reserved Threads slot is separate from all such declarations. -/
namespace Reference.Validity.RootKind
open OpeningAccess SealLayout

-- spec: perm.root perm.root.spawn perm.root.deadlock perm.root.duplicate
inductive Kind where
  | abort | heap | globals | spawn | deadlock
  | additional (id : Nat)
  deriving DecidableEq

-- spec: perm.root perm.root.spawn
inductive Name where
  | resolved (k : Kind)
  | threads
  | ordinary (id : Nat)

-- spec: perm.root perm.root.spawn
def resolve : Name → Except Unit Kind
  | .resolved k => .ok k
  | _ => .error ()

-- spec: perm.root perm.root.spawn
theorem resolved (n : Name) (k : Kind) :
    resolve n = .ok k ↔ n = .resolved k := by
  cases n <;> simp [resolve]

-- spec: perm.root perm.root.spawn
def stage := Stage.ofDecision resolve (fun n k => n = .resolved k) resolved

-- spec: perm.root perm.root.spawn
theorem replaced : stage.check (.resolved .spawn) = .ok .spawn ∧
    stage.check .threads = .error () := ⟨rfl,rfl⟩

-- spec: perm.root perm.fungible.builtin
def identity : Kind → Nat
  | .abort => 0
  | .heap => 1
  | .globals => 2
  | .spawn => 3
  | .deadlock => 4
  | .additional i => i + 5

-- spec: perm.root perm.fungible.builtin
theorem exact_name (a b : Kind) : identity a = identity b ↔ a = b := by
  let decode : Nat → Kind
    | 0 => .abort
    | 1 => .heap
    | 2 => .globals
    | 3 => .spawn
    | 4 => .deadlock
    | n + 5 => .additional n
  have left (k : Kind) : decode (identity k) = k := by cases k <;> rfl
  exact ⟨fun h => (left a).symm.trans ((congrArg decode h).trans (left b)),congrArg identity⟩

-- spec: perm.root perm.fungible.builtin
theorem fungible (env : ScopeTupleLaw.Env) (k : Kind) :
    ScopeTupleLaw.Has env (.atom (.root (identity k))) := .root

-- spec: perm.root perm.struct
def schema (h : Home) : Schema := ⟨h,[⟨.seal,.within h,true⟩],true⟩

-- spec: perm.root perm.struct
theorem barrier (h : Home) : Sealed (schema h) := by
  right
  exact ⟨_,rfl,fun _ => Iff.rfl,rfl⟩

-- spec: perm.root perm.struct
theorem ordinary (h : Home) :
    SealLayout.stage.check ⟨.ordinary,schema h⟩ = .ok (schema h) ∧
    (schema h).discard = true ∧
    (schema h).fields.filter (fun f => decide (f.part ≠ .seal)) = [] :=
  ⟨(Stage.accepts ..).mpr ⟨rfl,barrier h,rfl⟩,rfl,rfl⟩

-- spec: perm.root perm.struct
theorem outside (h : Home) (r : SealBoundary.Source)
    (d : SealBoundary.Direct r.act) (foreign : ¬ Descendant h r.caller.home) :
    (SealBoundary.source (schema h)).check r = .error () ∧
    (SealBoundary.core (schema h)).check (SealBoundary.lower r) = .error () := by
  constructor
  · rw [Stage.errors]
    exact fun ⟨_,gate,_⟩ => foreign (gate d)
  · rw [Stage.errors]
    exact fun ⟨_,ok⟩ => foreign (((SealAgreement.core_iff (barrier h) _ _).mp ok).1 d)

end Reference.Validity.RootKind
