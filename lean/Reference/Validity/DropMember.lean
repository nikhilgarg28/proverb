import Reference.Validity.DropGeneric

/-! The class fragment for a selected member. A logical index carries
its resolved identity. This pass neither supplies type binders for a
member nor introduces any operation on the surrounding Try context.
Any other required bounds are checked separately. -/
namespace Reference.Validity.DropMember
open DropStatus DropBound

-- spec: gen.assoc.discard
inductive Binder where
  | logical (id : Nat)
  | typeArg (id : Nat)

-- spec: gen.assoc.discard
structure Decl where
  binders : List Binder
  needCopy : Bool
  bound : Bound

-- spec: gen.assoc.discard
structure Output where
  copy : Bool
  method : Option Contract

-- spec: gen.assoc.discard
def logical : Binder → Bool
  | .logical _ => true
  | .typeArg _ => false

-- spec: gen.assoc.discard
def Legal (d : Decl) :=
  (∀ n, Binder.typeArg n ∉ d.binders) ∧ (d.needCopy = true → d.bound.marked = false)

-- spec: gen.assoc.discard
def declare (d : Decl) : Except Unit Decl :=
  if d.binders.all logical && !(d.needCopy && d.bound.marked) then .ok d else .error ()

-- spec: gen.assoc.discard
theorem logical_only (bs : List Binder) :
    bs.all logical = true ↔ ∀ n, Binder.typeArg n ∉ bs := by
  rw [List.all_eq_true]
  constructor
  · intro h n m; cases h _ m
  · intro h b m
    cases b with
    | logical => rfl
    | typeArg n => exact False.elim (h n m)

-- spec: gen.assoc.discard
theorem declared (d o : Decl) : declare d = .ok o ↔ Legal d ∧ d = o := by
  have guard : (d.binders.all logical && !(d.needCopy && d.bound.marked)) = true ↔
      Legal d := by
    rw [Bool.and_eq_true,logical_only]
    unfold Legal
    cases d.needCopy <;> cases d.bound.marked <;> simp
  unfold declare
  split <;> rename_i h <;> rw [guard] at h <;> simp [h]

-- spec: gen.assoc.discard
def declaration : Stage Decl Decl Unit :=
  Stage.ofDecision declare (fun d o => Legal d ∧ d = o) declared

-- spec: gen.assoc.discard
def Supplies (a : Output) (d : Decl) :=
  (a.copy = true → classify a.method = .discard) ∧
  (d.needCopy = true → a.copy = true) ∧ Admits d.bound a.method

-- spec: gen.assoc.discard
def supply (a : Output) (d : Decl) : Except Unit Output :=
  if (!a.copy || decide (classify a.method = .discard)) &&
      ((!d.needCopy || a.copy) && allows d.bound a.method) then .ok a else .error ()

-- spec: gen.assoc.discard
theorem supplied (a : Output) (d : Decl) (o : Output) :
    supply a d = .ok o ↔ Supplies a d ∧ a = o := by
  have guard : ((!a.copy || decide (classify a.method = .discard)) &&
      ((!d.needCopy || a.copy) && allows d.bound a.method)) = true ↔ Supplies a d := by
    unfold Supplies
    cases a.copy <;> cases d.needCopy <;> simp [allowed]
  unfold supply
  split <;> rename_i h <;> rw [guard] at h <;> simp [h]

-- spec: gen.assoc.discard
def implementation (a : Output) : Stage Decl Output Unit :=
  Stage.ofDecision (supply a) (fun d o => Supplies a d ∧ a = o) (supplied a)

-- spec: gen.assoc.discard
def stage (a : Output) : Stage Decl Output (Sum Unit Unit) := declaration.thenDo (implementation a)

-- spec: gen.assoc.discard
theorem checked (a : Output) (d : Decl) (o : Output) :
    (stage a).check d = .ok o ↔ Legal d ∧ Supplies a d ∧ a = o := by
  rw [Stage.accepts]
  change (∃ w, (Legal d ∧ d = w) ∧ Supplies a w ∧ a = o) ↔ _
  exact ⟨by rintro ⟨_,⟨h,rfl⟩,ok⟩; exact ⟨h,ok⟩,fun h => ⟨_,⟨h.1,rfl⟩,h.2⟩⟩

-- spec: gen.assoc.discard
theorem unmarked_output (ok : (stage a).check d = .ok o) (plain : d.bound.marked = false) :
    classify o.method = .discard := by
  obtain ⟨_,yes,rfl⟩ := (checked ..).mp ok
  exact yes.2.2.1 plain

-- spec: gen.assoc.discard
theorem generic_use (ok : (stage a).check d = .ok o)
    (invoke : CoreDrop.Invoke V S) (env : Option Contract → S) (v : V) (k : Nat)
    (uniform : DropGeneric.Uniform invoke env v k d.bound x) :
    ∃ r, DropUse.Use invoke (env o.method) v k d.bound o.method x r := by
  obtain ⟨_,yes,rfl⟩ := (checked ..).mp ok
  obtain ⟨r,call⟩ := uniform a.method yes.2.2
  exact ⟨r,((DropUse.composed ..).mp call).2⟩

-- spec: gen.assoc.discard
def inContext {T : Type} (a : Output) (input : Decl × T) :=
  ((stage a).check input.1).map (fun o => (o,input.2))

-- spec: gen.assoc.discard
theorem frame {T : Type} (a : Output) (input : Decl × T) (o : Output × T) :
    inContext a input = .ok o ↔ Legal input.1 ∧ Supplies a input.1 ∧
      a = o.1 ∧ input.2 = o.2 := by
  rcases o with ⟨out,ctx⟩
  change _ ↔ Legal input.1 ∧ Supplies a input.1 ∧ a = out ∧ input.2 = ctx
  have h : inContext a input = .ok (out,ctx) ↔ (stage a).check input.1 = .ok out ∧ input.2 = ctx := by
    unfold inContext
    cases (stage a).check input.1 <;> simp [Except.map]
  rw [h,checked]; simp only [and_assoc]

-- spec: gen.assoc.discard
def contextual (T : Type) (a : Output) : Stage (Decl × T) (Output × T) Unit :=
  Stage.ofDecision (inContext a)
    (fun i o => Legal i.1 ∧ Supplies a i.1 ∧ a = o.1 ∧ i.2 = o.2) (frame a)

end Reference.Validity.DropMember
