import Reference.Validity.ContractColumns
import Reference.Validity.PermissionChoice

/-! At a successful call, the returned identities and specialized types
are already known. Install the facts and permission places with the
caller bindings. Unnamed outputs remain in the same scope. -/
namespace Reference.Validity.ContractOutputs
open ContractList ContractColumns PermissionChoice PermissionType

-- spec: fn.contract.explicit.named fn.contract.explicit
inductive Output where
  | fact (proposition : Nat)
  | permission (place : Nat) (type : Ty)

-- spec: fn.contract.explicit.named fn.contract.explicit
abbrev Local := Output × Option Nat

-- spec: fn.contract.explicit.named fn.contract.explicit
def candidate : Local → Option Candidate
  | (.permission p t,n) => some ⟨p,n.isSome,t⟩
  | (.fact _,_) => none

-- spec: fn.contract.explicit.named fn.contract.explicit
def Known (env : List Local) (p : Nat) := ∃ n, (.fact p,n) ∈ env

-- spec: fn.contract.explicit.named fn.contract.explicit
inductive Enters : List Local → List Local → List Local → Prop where
  | done : Enters env [] env
  | next : Enters (x :: env) xs dst → Enters env (x :: xs) dst

-- spec: fn.contract.explicit.named fn.contract.explicit
def enter (env xs : List Local) : Except Unit (List Local) := .ok (xs.reverse ++ env)

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem entered (env xs dst : List Local) :
    enter env xs = .ok dst ↔ Enters env xs dst := by
  constructor
  · intro h; cases h
    induction xs generalizing env with
    | nil => exact .done
    | cons x xs ih =>
      rw [List.reverse_cons,List.append_assoc]
      exact .next (ih _)
  · intro h
    induction h with
    | done => rfl
    | next _ ih => simpa [enter,List.append_assoc] using ih

-- spec: fn.contract.explicit.named fn.contract.explicit
def stage (env : List Local) : Stage (List Local) (List Local) Unit :=
  Stage.ofDecision (enter env) (Enters env) (entered env)

-- spec: fn.contract.explicit.named fn.contract.explicit
def pipeline (decl : Signature Output) (target : Dispatch) (env : List Local) :=
  ContractColumns.pipeline decl target (stage env)

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem returned (decl : Signature Output) (target : Dispatch)
    (env dst : List Local) (args : Args Nat) :
    (pipeline decl target env).check args = .ok dst ↔
      ∃ xs, Binds decl args xs ∧ Enters env xs dst :=
  ContractColumns.applied ..

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem present (h : Enters env xs dst) (x : Local) :
    x ∈ dst ↔ x ∈ xs ∨ x ∈ env := by
  rw [← entered,enter,Except.ok.injEq] at h
  rw [← h,List.mem_append,List.mem_reverse]

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem facts (h : Enters env xs dst) (p : Nat) :
    Known dst p ↔ Known xs p ∨ Known env p := by
  simp only [Known,present h,exists_or]

-- spec: fn.contract.explicit.named fn.contract.explicit fn.contract.find.choice
theorem available (h : Enters env xs dst) (p : Nat) (t : Ty) (b : Bool) :
    (⟨p,b,t⟩ : Candidate) ∈ dst.filterMap candidate ↔
    ∃ n : Option Nat, n.isSome = b ∧
      ((Output.permission p t,n) ∈ xs ∨ (Output.permission p t,n) ∈ env) := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨(_|⟨q,u⟩),n⟩,m,e⟩
    · cases e
    · simp only [candidate,Option.some.injEq,Candidate.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      exact ⟨n,rfl,(present h _).mp m⟩
  · rintro ⟨n,rfl,mem⟩
    exact ⟨_,(present h _).mpr mem,rfl⟩

-- spec: fn.contract.explicit.named fn.contract.explicit fn.contract.find.choice
theorem unnamed (h : Enters env xs dst) (m : (.permission p t,none) ∈ xs) :
    (⟨p,false,t⟩ : Candidate) ∈ dst.filterMap candidate :=
  (available h ..).mpr ⟨none,rfl,.inl m⟩

-- spec: fn.contract.explicit.named fn.contract.explicit
theorem all_unnamed (decl : Signature Output) (target : Dispatch) (env : List Local) :
    (pipeline decl target env).check (.named []) =
      .ok ((decl.map (fun d => (d.2,none))).reverse ++ env) := by
  rw [returned]
  let xs : List Local := decl.map (fun d => (d.2,none))
  refine ⟨xs,⟨?_,?_,?_⟩,(entered ..).mp rfl⟩
  · simp [xs,Function.comp_def]
  · exact ⟨.nil,by simp⟩
  · simp only [xs,List.map_map,Function.comp_def]
    apply List.map_congr_left
    rintro ⟨(_|(_|k)),_⟩ _ <;> rfl

end Reference.Validity.ContractOutputs
