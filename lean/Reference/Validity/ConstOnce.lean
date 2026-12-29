import Reference.Validity.Stage
import Reference.Validity.Index

/-! Const-generic checking at the proof-obligation boundary. X ranges
over all typed environments of a declaration, including const arguments.
The ordinary typing and control-flow rules supply the obligations of a
body. Only the declaration has access to that body. A caller supplies an
environment to the published bounds and preconditions. -/
namespace Reference.Validity.ConstOnce

variable {X : Type}

/-- Static formation is unconditional. Proof obligations can rely on
the path condition. The condition's own obligations precede the split. -/
-- spec: gen.const.once
inductive Body (X : Type) where
  | form (p : Prop)
  | prove (p : X → Prop)
  | both (a b : Body X)
  | branch (test : X → Bool) (yes no : Body X)

-- spec: gen.const.once
def Formed : Body X → Prop
  | .form p => p
  | .prove _ => True
  | .both a b | .branch _ a b => Formed a ∧ Formed b

-- spec: gen.const.once
def Safe (x : X) : Body X → Prop
  | .form _ => True
  | .prove p => p x
  | .both a b => Safe x a ∧ Safe x b
  | .branch test a b => if test x then Safe x a else Safe x b

/-- One symbolic walk. The same branch rule handles conditions on
ordinary arguments and on consts. No set of call sites is an input. -/
-- spec: gen.const.once
def obligations (ctx : X → Prop) : Body X → Prop
  | .form p => p
  | .prove p => ∀ x, ctx x → p x
  | .both a b => obligations ctx a ∧ obligations ctx b
  | .branch test a b =>
    obligations (fun x => ctx x ∧ test x = true) a ∧
    obligations (fun x => ctx x ∧ test x = false) b

-- spec: gen.const.once
theorem universal (ctx : X → Prop) (body : Body X) :
    obligations ctx body ↔ Formed body ∧ ∀ x, ctx x → Safe x body := by
  induction body generalizing ctx with
  | form | prove => simp [obligations, Formed, Safe]
  | both _ _ a b =>
    rw [obligations, a, b, Formed]
    simp only [Safe]
    grind
  | branch test yes no a b =>
    rw [obligations, a, b, Formed]
    constructor
    · rintro ⟨⟨fa,ha⟩,⟨fb,hb⟩⟩
      refine ⟨⟨fa,fb⟩, fun x hx => ?_⟩
      cases h : test x with
      | true => simpa [Safe, h] using ha x ⟨hx,h⟩
      | false => simpa [Safe, h] using hb x ⟨hx,h⟩
    · rintro ⟨⟨fa,fb⟩,h⟩
      refine ⟨⟨fa, ?_⟩, ⟨fb, ?_⟩⟩ <;> rintro x ⟨hx,hit⟩ <;>
        simpa [Safe, hit] using h x hx

-- spec: gen.const.once
structure Interface (X : Type) where
  bounds : X → Prop
  needs : X → Prop

-- spec: gen.const.once
def Admitted (s : Interface X) (x : X) := s.bounds x ∧ s.needs x

-- spec: gen.const.once
def Valid (s : Interface X) (body : Body X) : Prop :=
  Formed body ∧ ∀ x, s.bounds x → s.needs x → Safe x body

/-- Different constructors make a repeated body check observable even
when the same proposition is owed at a use. -/
-- spec: gen.const.once
inductive Task (X : Type) where
  | declaration (condition : Prop)
  | use (actual : X) (bounds needs : Prop)

-- spec: gen.const.once
def discharge : Task X → Prop
  | .declaration p => p
  | .use _ bounds needs => bounds ∧ needs

-- spec: gen.const.once
def instantiate (s : Interface X) (x : X) : Task X :=
  .use x (s.bounds x) (s.needs x)

-- spec: gen.const.once
def plan (s : Interface X) (body : Body X) (uses : List X) : List (Task X) :=
  .declaration (obligations (Admitted s) body) :: uses.map (instantiate s)

/-- The independent relation specifies semantic validity of the declaration
obligation, together with the exact substitution at each use. -/
-- spec: gen.const.once
inductive Calls (s : Interface X) : List X → List (Task X) → Prop where
  | nil : Calls s [] []
  | cons : Calls s xs ts → Calls s (x :: xs) (.use x (s.bounds x) (s.needs x) :: ts)

-- spec: gen.const.once
theorem calls (s : Interface X) (xs : List X) (ts : List (Task X)) :
    xs.map (instantiate s) = ts ↔ Calls s xs ts := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons ih
  · intro h
    induction h <;> simp_all [instantiate]

-- spec: gen.const.once
def Schedule (s : Interface X) (body : Body X) (xs : List X) (ts : List (Task X)) : Prop :=
  ∃ p rest, ts = .declaration p :: rest ∧ (p ↔ Valid s body) ∧ Calls s xs rest

-- spec: gen.const.once
theorem schedule (s : Interface X) (body : Body X) (xs : List X) (ts : List (Task X)) :
    plan s body xs = ts ↔ Schedule s body xs ts := by
  have ok : obligations (Admitted s) body ↔ Valid s body := by
    rw [universal]; simp [Valid, Admitted]
  constructor
  · rintro rfl
    exact ⟨_,_,rfl,ok,(calls ..).mp rfl⟩
  · rintro ⟨p,rest,rfl,valid,tail⟩
    rw [plan, (calls ..).mpr tail, propext (ok.trans valid.symm)]

/-- This stage emits proof obligations. It does not attempt to decide
arbitrary propositions. -/
-- spec: gen.const.once
def stage (s : Interface X) (body : Body X) : Stage (List X) (List (Task X)) Unit :=
  Stage.ofDecision (fun xs => .ok (plan s body xs) : List X → Except Unit (List (Task X)))
    (Schedule s body) (fun xs ts => by simp [schedule])

-- spec: gen.const.once
theorem once (s : Interface X) (body : Body X) (xs : List X) :
    (plan s body xs).filter (fun t => match t with | .declaration _ => true | _ => false) =
      [.declaration (obligations (Admitted s) body)] := by
  simp [plan, List.filter_map, Function.comp_def, instantiate]

-- spec: gen.const.once
theorem accepted (s : Interface X) (body : Body X) (xs : List X) :
    (∀ t ∈ plan s body xs, discharge t) ↔ Valid s body ∧ ∀ x ∈ xs, Admitted s x := by
  simp [plan, discharge, instantiate, universal, Admitted, Valid]

/-- The guarantee obtained from a successful use does not require a
second proof of the body, even at a previously unseen argument. -/
-- spec: gen.const.once
theorem reuse (s : Interface X) (body : Body X) (x : X) (checked : Valid s body)
    (use : discharge (instantiate s x)) : Safe x body :=
  checked.2 x use.1 use.2

/-- New uses append their own obligations. Existing uses and the
declaration obligation are unchanged. -/
-- spec: gen.const.once
theorem more (s : Interface X) (body : Body X) (xs ys : List X) :
    plan s body (xs ++ ys) = plan s body xs ++ ys.map (instantiate s) := by
  simp [plan]

-- spec: gen.const.once
theorem order (s : Interface X) (body : Body X) (xs : List X) (ts : List (Task X))
    (reorder : ts.Perm (plan s body xs)) :
    (∀ t ∈ ts, discharge t) ↔ Valid s body ∧ ∀ x ∈ xs, Admitted s x := by
  simp only [reorder.mem_iff, accepted]

-- spec: gen.const.once
theorem dead_arm (ctx : X → Prop) (a : Body X) :
    ¬ obligations ctx (.branch (fun _ => true) a (.form False)) := by
  simp [obligations]

-- spec: gen.const.once
theorem conditional (ctx : Nat → Prop) :
    obligations ctx (.branch (fun n => decide (0 < n)) (.prove (fun n => 0 < n)) (.form True)) := by
  simp [obligations]

/-- For a target-specific usize domain use any bounded environment with
a zero witness. The proof never requires an unbounded machine length. -/
-- spec: gen.const.once core.check.element
theorem first (length : X → Nat) (zero : X) (empty : length zero = 0) (uses : List X) :
    ¬ ∀ t ∈ plan ⟨fun _ => True, fun _ => True⟩ (.prove (fun x => 0 < length x)) uses,
      discharge t := by
  rw [accepted]
  exact fun h => Nat.lt_irrefl 0 (empty ▸ h.1.2 zero trivial trivial)

-- spec: gen.const.once core.check.element
theorem head (length : X → Nat) (uses : List X) :
    (∀ t ∈ plan ⟨fun _ => True, fun x => 0 < length x⟩ (.prove (fun x => 0 < length x)) uses,
      discharge t) ↔ ∀ x ∈ uses, 0 < length x := by
  simp [accepted, Valid, Formed, Safe, Admitted]

-- spec: gen.const.once core.check.element
theorem fixtures :
    let b := Body.prove (fun n : Nat => 0 < n)
    (∀ t ∈ plan ⟨fun _ => True, fun n => 0 < n⟩ b [3], discharge t) ∧
    ¬ (∀ t ∈ plan ⟨fun _ => True, fun _ => True⟩ b [3], discharge t) := by
  exact ⟨(head id [3]).mpr (by simp), first id 0 rfl [3]⟩

open Proverb.CoreSpec Proverb.CoreSpec.Run

/-- Even an empty list of observed calls leaves the same universal
declaration obligation. Once proved, an arbitrary new use that meets
the interface obtains the actual address of element zero. -/
-- spec: gen.const.once core.check.element core.dyn.steps ops.by.prop
theorem read_zero {P : Kernel.Program} {U : Kernel.Ty} {stride : Nat}
    (s : Interface X) (length : X → Nat) (xs : List X) (x : X)
    (done : ∀ t ∈ plan s (.prove (fun x => 0 < length x)) xs, discharge t)
    (use : discharge (instantiate s x)) (layout : size P U = .ok stride)
    (l : Loc) (heap : Heap) :
    elementAt P l (.array U (.lit (length x))) none 0 heap = .ok (.at l U none, heap) := by
  have positive : 0 < length x := reuse _ _ x ((accepted ..).mp done).1 use
  rw [Index.element Index.Sequence.array layout]
  simp [positive]

end Reference.Validity.ConstOnce
