import Reference.Validity.PointerOrder
import Reference.Validity.TupleCatalog

/-! The pointer rule only licenses matching data pointer types.
Type identities here have already been resolved. An operator borrows
the pointer values and never borrows their referents. -/
namespace Reference.Validity.PointerCall
open PointerSpace PointerOrder TupleCatalog

-- spec: gen.std.pointer
inductive Kind where
  | data (pointee : Nat)
  | function (signature : Nat)
  | integer

-- spec: gen.std.pointer
inductive Request where
  | compare (left right : Kind) (grade : Runtime)
  | toInteger (pointee : Nat)
  | fromInteger (pointee : Nat)

-- spec: gen.std.pointer
structure Entry where
  grade : Runtime
  args : EqualityCall.Call

-- spec: gen.std.pointer
def select : Request → Except Unit Entry
  | .compare (.data a) (.data b) g => (fun c => Entry.mk g c) <$> EqualityCall.prepare (a,b)
  | _ => .error ()

-- spec: gen.std.pointer
def Valid (r : Request) (e : Entry) : Prop :=
  r = .compare (.data e.args.ty) (.data e.args.ty) e.grade ∧
    e.args.left = .shared ∧ e.args.right = .shared

-- spec: gen.std.pointer
theorem selected (r : Request) (e : Entry) : select r = .ok e ↔ Valid r e := by
  cases e with | mk grade c =>
    cases r with
    | toInteger | fromInteger => simp [Valid,select]
    | compare a b g =>
      cases a <;> cases b <;> simp [Valid,select]
      rename_i i j
      rcases c with ⟨t,x,y⟩
      by_cases same : i = j
      · subst j
        simp [EqualityCall.prepare,Functor.map,Except.map,eq_comm,and_assoc,and_left_comm]
      · simp only [EqualityCall.prepare,same,↓reduceIte,Functor.map,Except.map]
        exact iff_of_false (fun h => nomatch h)
          (by rintro ⟨⟨rfl,rfl,_⟩,_⟩; exact same rfl)

-- spec: gen.std.pointer
def stage : Stage Request Entry Unit := Stage.ofDecision select Valid selected

-- spec: gen.std.pointer
theorem callable (r : Request) : (∃ e, select r = .ok e) ↔
    ∃ t g, r = .compare (.data t) (.data t) g := by
  simp only [selected,Valid]
  constructor
  · rintro ⟨e,rfl,_⟩; exact ⟨_,_,rfl⟩
  · rintro ⟨t,g,rfl⟩; exact ⟨⟨g,⟨t,.shared,.shared⟩⟩,rfl,rfl,rfl⟩

-- spec: gen.std.pointer
theorem excluded (t u : Nat) (g : Runtime) :
    select (.compare (.function t) (.function u) g) = .error () ∧
    select (.toInteger t) = .error () ∧ select (.fromInteger u) = .error () ∧
    select (.compare .integer (.data t) g) = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

variable {S : Type} {w : Placement} (args : EqualityCall.Operands (Ptr w) S)

-- spec: gen.std.pointer
abbrev Answer := Sum Bool (Option Ordering)

-- spec: gen.std.pointer gen.std
def invoke (e : Entry) : Answer × S :=
  match e.grade with
  | .partialEq | .eq => Prod.map Sum.inl id (EqualityCall.evaluate (view w) args)
  | .partialOrd => Prod.map Sum.inr id (OrderCall.evaluate args (method w .partialOrd))
  | .ord => Prod.map Sum.inr id (OrderCall.evaluate args (method w .ord))

-- spec: gen.std.pointer
def Result (e : Entry) (out : Answer × S) : Prop :=
  let p := args.left args.state
  let q := args.right args.state
  out.2 = args.state ∧ match e.grade, out.1 with
    | .partialEq, .inl b | .eq, .inl b => b = true ↔ word w p = word w q
    | .partialOrd, .inr (some d) | .ord, .inr (some d) => ModelOrder.Describes (le w) p q d
    | _, _ => False

-- spec: gen.std.pointer gen.std
theorem invoked (e : Entry) (out : Answer × S) : invoke args e = out ↔ Result args e out := by
  have exactEq (p q : Ptr w) (b : Bool) :
      (view w).eq p q = b ↔ (b = true ↔ word w p = word w q) := by
    rw [← (addresses w p q).1]
    cases b <;> cases (view w).eq p q <;> simp
  have exactCmp (p q : Ptr w) (d : Ordering) :
      cmp w p q = d ↔ ModelOrder.Describes (le w) p q d :=
    ⟨fun h => h ▸ (ordered w).agrees p q,ModelOrder.unique ((ordered w).agrees p q)⟩
  cases e with | mk grade c =>
    rcases out with ⟨b|(_|d),s⟩ <;> cases grade <;>
      simp [invoke,Result,EqualityCall.evaluate,OrderCall.evaluate,method,OrderRelation.ofOrd,
        Prod.map,exactEq,exactCmp,and_comm,@eq_comm S]

-- spec: gen.std.pointer
def execution : Stage Entry (Answer × S) Empty where
  check e := .ok (invoke args e)
  valid := Result args
  rejects _ _ := False
  accepts e out := by rw [Except.ok.injEq]; exact invoked args e out
  errors _ e := nomatch e

-- spec: gen.std.pointer
def pipeline := stage.thenDo (execution args)

-- spec: gen.std.pointer
theorem accepted (r : Request) (out : Answer × S) :
    (pipeline args).check r = .ok out ↔ ∃ e, Valid r e ∧ Result args e out :=
  Stage.accepts ..

-- spec: gen.std.pointer mem.cell.identity
theorem unchanged (r : Request) (out : Answer × S) (h : (pipeline args).check r = .ok out) :
    out.2 = args.state := by
  obtain ⟨_,_,result⟩ := (accepted ..).mp h
  exact result.1

-- spec: gen.std.pointer
theorem refused (r : Request) :
    (pipeline args).check r = .error (.inl ()) ↔
      ¬ ∃ t g, r = .compare (.data t) (.data t) g := by
  rw [Stage.errors,← callable]
  change (¬ ∃ e, Valid r e) ↔ _
  simp only [selected]

end Reference.Validity.PointerCall
