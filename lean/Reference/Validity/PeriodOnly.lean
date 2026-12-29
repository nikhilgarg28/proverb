import Reference.Validity.AliasKeys

/-! Access to resolved runtime members. Logical predicates and method declarations are outside the runtime use relation. A reference through an import or generic bound retains the identity of the trait member. Only the block elaboration creates the inserted call form. -/
namespace Reference.Validity.PeriodOnly
open AliasKeys

-- spec: ops.using.only ops.using.period.only
inductive Member where
  | enter (c : Component) | leave (c : Component)
  | start (period : Nat) | stop (period : Nat)
  deriving DecidableEq

-- spec: ops.using.only ops.using.period.only
inductive Use where
  | call | method | value
  deriving DecidableEq

-- spec: ops.using.only ops.using.period.only
inductive Target where
  | protocol (m : Member)
  | other (id : Nat)
  | destructor
  deriving DecidableEq

-- spec: ops.using.only ops.using.period.only
inductive Reference where
  | written (how : Use) (target : Target)
  | inserted (m : Member)
  deriving DecidableEq

-- spec: ops.using.only ops.using.period.only
inductive Permitted : Reference → Prop where
  | ordinary : Permitted (.written u (.other i))
  | usingCall : Permitted (.inserted m)

-- spec: ops.using.only ops.using.period.only
def allowed : Reference → Bool
  | .written _ (.protocol _) | .written _ .destructor => false
  | _ => true

-- spec: ops.using.only ops.using.period.only
theorem permitted (x : Reference) : allowed x = true ↔ Permitted x := by
  constructor
  · rcases x with ⟨u,_|_|_⟩ | m <;> intro h <;> first | cases h; constructor | contradiction
  · intro h; cases h <;> rfl

-- spec: ops.using.only ops.using.period.only
def inspect (xs : List Reference) : Except Unit (List Reference) :=
  if xs.all allowed then .ok xs else .error ()

-- spec: ops.using.only ops.using.period.only
def Safe (xs : List Reference) := ∀ x ∈ xs, Permitted x

-- spec: ops.using.only ops.using.period.only
theorem inspected (xs ys : List Reference) : inspect xs = .ok ys ↔ Safe xs ∧ xs = ys := by
  rw [inspect,guard_success,Except.ok.injEq]
  simp only [List.all_eq_true,permitted,Safe]

-- spec: ops.using.only ops.using.period.only
def stage := Stage.ofDecision inspect (fun xs ys => Safe xs ∧ xs = ys) inspected

-- spec: ops.using.only ops.using.period.only
theorem forbidden (u : Use) (m : Member) (before after : List Reference) :
    stage.check (before ++ .written u (.protocol m) :: after) = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h,_⟩
  cases h (.written u (.protocol m)) (by simp)

-- spec: ops.using.only ops.using.period.only
theorem exact_source (xs : List Reference) :
    stage.check xs = .ok xs ↔
    (∀ u m, Reference.written u (.protocol m) ∉ xs) ∧
    (∀ u, Reference.written u .destructor ∉ xs) := by
  rw [Stage.accepts]
  change Safe xs ∧ xs = xs ↔ _
  constructor
  · rintro ⟨h,_⟩
    constructor
    · intro u m mem; cases h (.written u (.protocol m)) mem
    · intro u mem; cases h (.written u .destructor) mem
  · rintro ⟨p,d⟩
    refine ⟨?_,rfl⟩
    rintro (⟨u,_|_|_⟩|m) mem
    · exact (p _ _ mem).elim
    · exact .ordinary
    · exact (d _ mem).elim
    · exact .usingCall

-- spec: ops.using.only ops.using.period.only
theorem surrounding (before after : List Member) (body : List Reference) :
    Safe (before.map .inserted ++ body ++ after.map .inserted) ↔ Safe body := by
  simp only [Safe,List.forall_mem_append,List.forall_mem_map]
  exact ⟨fun h => h.1.2,fun h => ⟨⟨fun _ _ => .usingCall,h⟩,fun _ _ => .usingCall⟩⟩

-- spec: ops.using.only
theorem helper :
    stage.check [.inserted (.enter .scope),.written .call (.other 1),.inserted (.leave .scope)] =
      .ok [.inserted (.enter .scope),.written .call (.other 1),.inserted (.leave .scope)] := rfl

-- spec: ops.using.only
theorem direct (m : Use) :
    stage.check [.written m (.protocol (.enter .scope))] = .error () ∧
    stage.check [.written m (.protocol (.leave .scopeMut))] = .error () :=
  ⟨forbidden _ _ [] [],forbidden _ _ [] []⟩

-- spec: ops.using.period.only
theorem hand (k : Nat) :
    stage.check [.written .call (.protocol (.start k))] = .error () ∧
    stage.check [.written .value (.protocol (.stop k))] = .error () :=
  ⟨rfl,rfl⟩

end Reference.Validity.PeriodOnly
