import Reference.Validity.RootDuplicate

/-! The declaration gate on trusted outputs. A finite type projection groups possibly held roots under fields, tuple parts and alternatives. Its leaves are the roots an ownership analysis says the type can hold, including through private fields. Inputs are the resolved needs in parameter form. Only the recognized trusted method gets its fixed exceptional signature. -/
namespace Reference.Validity.RootGive
open RootKind

-- spec: trust.import.roots.give
inductive Shape where
  | absent
  | own (k : Kind)
  | group (left right : Shape)
  deriving DecidableEq

-- spec: trust.import.roots.give
def Holds (k : Kind) : Shape → Prop
  | .absent => False
  | .own r => r = k
  | .group l r => Holds k l ∨ Holds k r

-- spec: trust.import.roots.give
def roots : Shape → List Kind
  | .absent => []
  | .own k => [k]
  | .group l r => roots l ++ roots r

-- spec: trust.import.roots.give
theorem reaches (s : Shape) (k : Kind) : k ∈ roots s ↔ Holds k s := by
  induction s with
  | absent | own => simp [roots,Holds,eq_comm]
  | group _ _ ih jh => simp [roots,Holds,ih,jh]

-- spec: trust.import.roots.give
inductive Input where
  | owned (k : Kind)
  | shared (k : Kind)
  | mutable (k : Kind)
  | other
  deriving DecidableEq

-- spec: trust.import.roots.give
structure Signature where
  needs : List Input
  result : Shape
  gives : List Shape
  deriving DecidableEq

-- spec: trust.import.roots.give
def Returns (s : Signature) (k : Kind) :=
  Holds k s.result ∨ ∃ t ∈ s.gives, Holds k t

-- spec: trust.import.roots.give
def outputs (s : Signature) := roots s.result ++ s.gives.flatMap roots

-- spec: trust.import.roots.give
theorem listed (s : Signature) (k : Kind) : k ∈ outputs s ↔ Returns s k := by
  simp [outputs,Returns,reaches]

-- spec: trust.import.roots.give perm.root.duplicate
def duplicate (k : Kind) : Signature := ⟨[.mutable k],.own k,[]⟩

-- spec: trust.import.roots.give perm.root.duplicate
structure Declaration where
  builtin : Option Kind
  signature : Signature

-- spec: trust.import.roots.give perm.root.duplicate
def Allowed (d : Declaration) :=
  match d.builtin with
  | some k => d.signature = duplicate k
  | none => ∀ k, Returns d.signature k → Input.owned k ∈ d.signature.needs

-- spec: trust.import.roots.give perm.root.duplicate
def permitted (d : Declaration) : Bool :=
  match d.builtin with
  | some k => decide (d.signature = duplicate k)
  | none => (outputs d.signature).all fun k => decide (Input.owned k ∈ d.signature.needs)

-- spec: trust.import.roots.give perm.root.duplicate
theorem permitted_iff (d : Declaration) : permitted d = true ↔ Allowed d := by
  obtain ⟨_|k,s⟩ := d <;> simp [permitted,Allowed,List.all_eq_true,listed]

-- spec: trust.import.roots.give perm.root.duplicate
def check (d : Declaration) : Except Unit Signature :=
  if permitted d then .ok d.signature else .error ()

-- spec: trust.import.roots.give perm.root.duplicate
theorem checked (d : Declaration) (s : Signature) :
    check d = .ok s ↔ Allowed d ∧ d.signature = s := by
  rw [check,guard_success,permitted_iff,Except.ok.injEq]

-- spec: trust.import.roots.give perm.root.duplicate
def stage := Stage.ofDecision check (fun d s => Allowed d ∧ d.signature = s) checked

-- spec: trust.import.roots.give perm.root
theorem ordinary (s : Signature) :
    stage.check ⟨none,s⟩ = .ok s ↔ ∀ k, Returns s k → Input.owned k ∈ s.needs := by
  rw [Stage.accepts]
  exact and_iff_left rfl

-- spec: trust.import.roots.give perm.root
theorem forbidden (s : Signature) (k : Kind) (h : Returns s k)
    (missing : Input.owned k ∉ s.needs) : stage.check ⟨none,s⟩ = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,ok,_⟩ => missing (ok _ h)

-- spec: trust.import.roots.give perm.root.duplicate
theorem exception (k : Kind) (s : Signature) :
    stage.check ⟨some k,s⟩ = .ok s ↔ s = duplicate k := by
  rw [Stage.accepts]
  exact and_iff_left rfl

-- spec: trust.import.roots.give perm.root.duplicate
theorem impersonation (k : Kind) :
    stage.check ⟨none,duplicate k⟩ = .error () ∧
    stage.check ⟨some k,duplicate k⟩ = .ok (duplicate k) :=
  ⟨forbidden _ k (.inl rfl) (by simp [duplicate]),(exception ..).mpr rfl⟩

-- spec: trust.import.roots.give perm.root.duplicate
theorem implements {r : RootDuplicate.Request} {o : RootDuplicate.Result}
    (ok : RootDuplicate.Valid r o) :
    let sig := duplicate o.returned
    stage.check ⟨some o.returned,sig⟩ = .ok sig ∧
    r.method = .duplicateMut ∧ r.store[r.index]? = some (.root o.returned) ∧
    o.store[o.fresh]? = some (.root o.returned) :=
  ⟨(impersonation _).2,ok.1,ok.2.1,(RootDuplicate.second ok).2.2⟩

end Reference.Validity.RootGive
