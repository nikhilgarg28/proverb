import Reference.Validity.ConstIdentity
import Reference.Validity.ConstOnce
import Reference.Validity.Traversal

/-! Omitted const arguments after ordinary type matching. A slot records a
formal binder paired with a typed actual, at any depth in an argument type
(including an explicitly supplied entry) or the expected result. A binder
is a resolved identity. Surrounding type inference supplies the alignments,
including information about the expected type obtained later in a body.
Propositions and permissions merely in scope do not contribute positions. -/
namespace Reference.Validity.ConstInference
open ConstIdentity

variable {V A : Type}

/-- A forest of aligned type positions in one declared value domain.
A position behind a non-invertible application is not a direct binder.
The matcher presents a whole opaque application as a possible actual. -/
-- spec: types.arg.const.infer
inductive Positions (X : Type) where
  | empty
  | slot (binder : Nat) (actual : X)
  | join (left right : Positions X)
  | proposition (inside : Positions X)

-- spec: types.arg.const.infer
structure Call (X : Type) where
  arguments : Positions X
  expected : Positions X
  ambient : Positions X := .empty

-- spec: types.arg.const.infer
inductive At (i : Nat) (x : X) : Positions X → Prop where
  | slot : At i x (.slot i x)
  | left : At i x a → At i x (.join a b)
  | right : At i x b → At i x (.join a b)

-- spec: types.arg.const.infer
def Source (c : Call X) (i : Nat) (x : X) : Prop :=
  At i x c.arguments ∨ At i x c.expected

-- spec: types.arg.const.infer
def collect (i : Nat) : Positions X → List X
  | .slot j x => if i = j then [x] else []
  | .join left right => collect i left ++ collect i right
  | .empty | .proposition _ => []

-- spec: types.arg.const.infer
theorem visit (i : Nat) (p : Positions X) (x : X) :
    x ∈ collect i p ↔ At i x p := by
  constructor
  · induction p with
    | empty | proposition => simp [collect]
    | slot j y =>
      by_cases h : i = j
      · subst j
        simp only [collect, ↓reduceIte, List.mem_singleton]
        rintro rfl
        exact .slot
      · simp [collect, h]
    | join a b l r =>
      rw [collect, List.mem_append]
      exact fun h => h.elim (fun a => .left (l a)) (fun b => .right (r b))
  · intro h
    induction h <;> simp_all [collect]

-- spec: types.arg.const.infer
def sources (c : Call X) (i : Nat) : List X :=
  collect i c.arguments ++ collect i c.expected

-- spec: types.arg.const.infer
theorem finds (c : Call X) (i : Nat) (x : X) :
    x ∈ sources c i ↔ Source c i x := by
  simp [sources, visit, Source]

-- spec: types.arg.const.infer
inductive Fault where
  | missing | conflict
  deriving DecidableEq

variable (known : Nat → List A → Option V)
local notation "Arg" => Argument V A

/-- At least one genuine contribution is required even when the domain
has just one possible value. Every contribution must denote the answer. -/
-- spec: types.arg.const.infer types.arg.const.same
def Valid (c : Call Arg) (i : Nat) (k : Key V A) : Prop :=
  (∃ x, Source c i x) ∧ ∀ x, Source c i x → Denotes known x k

-- spec: types.arg.const.infer types.arg.const.same
def Rejects (c : Call Arg) (i : Nat) : Fault → Prop
  | .missing => ¬ ∃ x, Source c i x
  | .conflict => ∃ x y, Source c i x ∧ Source c i y ∧ ¬ Same known x y

variable [DecidableEq V] [DecidableEq A]

-- spec: types.arg.const.infer types.arg.const.same
def infer (c : Call Arg) (i : Nat) : Except Fault (Key V A) :=
  match sources c i with
  | [] => .error .missing
  | a :: rest =>
    let k := key known a
    if rest.all (fun b => decide (key known b = k)) then .ok k else .error .conflict

-- spec: types.arg.const.infer types.arg.const.same
theorem accepts (c : Call Arg) (i : Nat) (k : Key V A) :
    infer known c i = .ok k ↔ Valid known c i k := by
  simp only [Valid, ← finds, ← key_iff]
  cases h : sources c i with
  | nil => simp [infer, h]
  | cons a rest =>
    simp only [infer, h, List.all_eq_true, decide_eq_true_eq, List.mem_cons]
    split <;> simp_all <;> grind

-- spec: types.arg.const.infer types.arg.const.same
theorem errors (c : Call Arg) (i : Nat) (e : Fault) :
    infer known c i = .error e ↔ Rejects known c i e := by
  cases e with
  | missing =>
    simp only [Rejects, ← finds]
    cases h : sources c i with
    | nil => simp [infer, h]
    | cons a rest => simp [infer, h]; split <;> simp
  | conflict =>
    simp only [Rejects, ← finds, identity]
    cases h : sources c i with
    | nil => simp [infer, h]
    | cons a rest =>
      simp only [infer, h, List.all_eq_true, decide_eq_true_eq]
      split
      · rename_i all
        simp only [List.mem_cons]
        grind
      · rename_i bad
        simp at bad
        obtain ⟨x,member,ne⟩ := bad
        exact iff_of_true rfl ⟨x,a,by simp [member],by simp,ne⟩

-- spec: types.arg.const.infer types.arg.const.same
def stage (c : Call Arg) : Stage Nat (Key V A) Fault :=
  ⟨Valid known c, Rejects known c, infer known c, accepts known c, errors known c⟩

/-- Duplication and reordering, including movement from argument type
to expected type, leave even the failure category unchanged. -/
-- spec: types.arg.const.infer types.arg.const.same
theorem invariant (a b : Call Arg) (i : Nat)
    (same : ∀ x, Source a i x ↔ Source b i x) :
    infer known a i = infer known b i := by
  cases h : infer known a i with
  | ok k =>
    apply Eq.symm
    rw [accepts]
    simpa only [Valid, same] using (accepts ..).mp h
  | error e =>
    apply Eq.symm
    rw [errors]
    have r := (errors ..).mp h
    cases e <;> simpa only [Rejects, same] using r

-- spec: types.arg.const.infer
theorem irrelevant (c : Call Arg) (facts scope : Positions Arg) (i : Nat) :
    infer known ⟨.join c.arguments (.proposition facts), c.expected, scope⟩ i =
      infer known c i := by
  simp [infer, sources, collect]

-- spec: types.arg.const.infer
theorem absent (c : Call Arg) (i : Nat) :
    infer known c i = .error .missing ↔ ¬ ∃ x, Source c i x :=
  errors known c i .missing

/-- Traverse the omitted binders in declaration order. The output
contains one identity per binder, never a partially solved tuple. -/
-- spec: types.arg.const.infer
def solve (c : Call Arg) (ids : List Nat) : Except Fault (List (Key V A)) :=
  ids.mapM (infer known c)

-- spec: types.arg.const.infer
theorem solved (c : Call Arg) (ids : List Nat) (out : List (Key V A)) :
    solve known c ids = .ok out ↔ Each (Valid known c) ids out :=
  traverse _ _ ids (fun i _ => accepts known c i) out

-- spec: types.arg.const.infer
def callStage (ids : List Nat) : Stage (Call Arg) (List (Key V A)) Unit :=
  Stage.ofDecision (fun c => solve known c ids) (fun c => Each (Valid known c) ids)
    (fun c => solved known c ids)

/-- The concat contract is visible even in the call lacking a result
annotation. Its equation is deliberately represented by a possible value
for K, so traversing propositions would change the verdict. -/
-- spec: types.arg.const.infer
def concat (n m : Nat) (expected : Option Nat) : Call (Argument Nat Nat) :=
  ⟨.join (.join (.slot 0 (.closed 0 n)) (.slot 1 (.closed 1 m)))
          (.proposition (.slot 2 (.closed 2 (n + m)))),
    match expected with
    | some k => .slot 2 (.closed 3 k)
    | none => .empty, .empty⟩

-- spec: types.arg.const.infer
theorem from_result (table : Nat → List Nat → Option Nat) (n m k : Nat) :
    solve table (concat n m (some k)) [0,1,2] = .ok [.value n, .value m, .value k] := rfl

-- spec: types.arg.const.infer
theorem no_result (table : Nat → List Nat → Option Nat) (n m : Nat) :
    solve table (concat n m none) [0,1,2] = .error .missing := rfl

/-- The type can supply a K that fails the precondition. Only the
separate use check tests arithmetic. -/
-- spec: types.arg.const.infer types.arg.const gen.const.once
theorem obligation (table : Nat → List Nat → Option Nat) (n m k : Nat) :
    let s : ConstOnce.Interface Nat := ⟨fun _ => True, fun t => t = n + m⟩
    solve table (concat n m (some k)) [0,1,2] = .ok [.value n,.value m,.value k] ∧
    (ConstOnce.discharge (ConstOnce.instantiate s k) ↔ k = n + m) := by
  exact ⟨from_result .., and_iff_right trivial⟩

-- spec: types.arg.const.infer gen.const.once
theorem fixtures (table : Nat → List Nat → Option Nat) :
    let s : ConstOnce.Interface Nat := ⟨fun _ => True, fun t => t = 3 + 4⟩
    solve table (concat 3 4 (some 7)) [0,1,2] = .ok [.value 3,.value 4,.value 7] ∧
    ConstOnce.discharge (ConstOnce.instantiate s 7) ∧
    solve table (concat 3 4 none) [0,1,2] = .error .missing :=
  ⟨(obligation table 3 4 7).1, (obligation table 3 4 7).2.mpr rfl, no_result ..⟩

end Reference.Validity.ConstInference
