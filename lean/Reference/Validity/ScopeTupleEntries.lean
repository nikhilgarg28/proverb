import Reference.Validity.ScopeTupleSame

/-! This pass checks the Fungible obligation of an otherwise well-formed
signature. Each slot contains the resolved base type, under any entry
borrow. Unreduced projections are abstract atoms whose bound comes from
the declaring interface. No value search is involved. -/
namespace Reference.Validity.ScopeTupleEntries
open ScopeTupleLaw (Ty Env Has inferLaw inferred)

-- spec: fn.contract.fungible
inductive Channel where
  | param | result | needs | gives

-- spec: fn.contract.fungible
structure Slot where
  channel : Channel
  ty : Ty

variable (env : Env)

-- spec: fn.contract.fungible
inductive Admits : Slot → Prop where
  | param : Admits ⟨.param,t⟩
  | result : Admits ⟨.result,t⟩
  | needs : Has env t → Admits ⟨.needs,t⟩
  | gives : Has env t → Admits ⟨.gives,t⟩

-- spec: fn.contract.fungible
def passes : Slot → Bool
  | ⟨.param,_⟩ | ⟨.result,_⟩ => true
  | ⟨.needs,t⟩ | ⟨.gives,t⟩ => inferLaw env t

-- spec: fn.contract.fungible
theorem admitted (s : Slot) : passes env s = true ↔ Admits env s := by
  constructor
  · rcases s with ⟨_|_|_|_,t⟩
    · exact fun _ => .param
    · exact fun _ => .result
    · exact fun ok => .needs ((inferred ..).mp ok)
    · exact fun ok => .gives ((inferred ..).mp ok)
  · intro h; cases h <;> first | rfl | exact (inferred ..).mpr (by assumption)

-- spec: fn.contract.fungible
def Valid (xs ys : List Slot) := (∀ s ∈ xs, Admits env s) ∧ xs = ys

-- spec: fn.contract.fungible
def check (xs : List Slot) : Except Unit (List Slot) :=
  if xs.all (passes env) then .ok xs else .error ()

-- spec: fn.contract.fungible
theorem checked (xs ys : List Slot) : check env xs = .ok ys ↔ Valid env xs ys := by
  simp only [check,guard_success,List.all_eq_true,admitted,Except.ok.injEq,Valid]

-- spec: fn.contract.fungible
def stage := Stage.ofDecision (check env) (Valid env) (checked env)

-- spec: fn.contract.fungible
theorem lone (s : Slot) : (stage env).check [s] = .ok [s] ↔ Admits env s := by
  rw [Stage.accepts]
  change Valid env [s] [s] ↔ _
  simp [Valid]

-- spec: fn.contract.fungible
theorem denied (s : Slot) (absent : ¬ Admits env s) {xs : List Slot} (m : s ∈ xs) :
    (stage env).check xs = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok,_⟩; exact absent (ok s m)

-- spec: fn.contract.fungible perm.fungible.builtin
theorem projection (n : Nat) :
    (stage env).check [⟨.needs,.atom (.parameter n)⟩] =
      .ok [⟨.needs,.atom (.parameter n)⟩] ↔ env.bound n = true := by
  rw [lone,← admitted,passes,ScopeTupleLaw.inferLaw,ScopeTupleLaw.known]

-- spec: fn.contract.fungible
theorem unbounded (h : env.bound n = false) :
    (stage env).check [⟨.needs,.atom (.parameter n)⟩] = .error () := by
  apply denied env _ _ (.head _)
  rw [← admitted,passes,ScopeTupleLaw.inferLaw,ScopeTupleLaw.known,h]
  decide

-- spec: fn.contract.fungible
theorem ordinary (t : Ty) (p q : Nat) :
    let xs : List Slot := [⟨.param,t⟩,⟨.needs,.atom (.proof p)⟩,
      ⟨.result,t⟩,⟨.gives,.atom (.proof q)⟩]
    (stage env).check xs = .ok xs := by
  refine (Stage.accepts ..).mpr ⟨?_,rfl⟩
  intro s m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact .param
  · exact .needs .proof
  · exact .result
  · exact .gives .proof

-- spec: fn.contract.fungible perm.fungible.builtin
theorem state (h : env.declared (.structureType n) = false) :
    let t : Ty := .atom (.structureType n)
    (stage env).check [⟨.needs,t⟩] = .error () ∧ (stage env).check [⟨.gives,t⟩] = .error () := by
  constructor <;> apply denied env _ _ (.head _)
  all_goals rw [← admitted,passes,ScopeTupleLaw.inferLaw,ScopeTupleLaw.known,h]; decide

-- spec: fn.contract.fungible
theorem label (n : Nat) : (stage env).check [⟨.needs,.atom (.other n)⟩] = .error () := by
  apply denied env _ _ (.head _)
  rw [← admitted,passes,ScopeTupleLaw.inferLaw,ScopeTupleLaw.known]
  decide

-- spec: fn.contract.fungible perm.fungible.builtin perm.fungible
theorem usable (t : Ty) (a b : Nat) :
    (stage env).check [⟨.needs,t⟩] = .ok [⟨.needs,t⟩] ↔
      (ScopeTupleSame.stage env t).check ⟨.ordinary,[.shared a,.shared b]⟩ = .ok (.same a b) := by
  rw [lone,Stage.accepts]
  constructor
  · intro h; cases h; exact .apply (by assumption)
  · intro h; cases h; exact .needs (by assumption)

end Reference.Validity.ScopeTupleEntries
