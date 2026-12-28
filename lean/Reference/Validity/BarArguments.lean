import Reference.Validity.BarResolve

/-! One application of a resolved path to an explicit generic
argument list. Nested paths use this judgment at their own layer.
A constructor relying on its expected type writes no angle list and
does not enter this stage. A path's spelling never selects the rule. -/
namespace Reference.Validity.BarArguments
open BarSyntax BarResolve

-- spec: syntax.any.type
inductive Site where
  | type | expression

-- spec: syntax.any.type
inductive Head where
  | preludeAny | other (id : Nat)

-- spec: syntax.any.type
inductive Arg (A : Type) where
  | other (id : Nat)
  | bars (value : A)

-- spec: syntax.any.type
inductive Lift (r : A → B → Prop) : Arg A → Arg B → Prop where
  | other : Lift r (.other i) (.other i)
  | bars : r x y → Lift r (.bars x) (.bars y)

-- spec: syntax.any.type
def convert (f : A → Except Unit B) : Arg A → Except Unit (Arg B)
  | .other i => .ok (.other i)
  | .bars x => (f x).map Arg.bars

-- spec: syntax.any.type
theorem converted {f : A → Except Unit B} {r : A → B → Prop}
    (ok : ∀ x y, f x = .ok y ↔ r x y) (x : Arg A) (y : Arg B) :
    convert f x = .ok y ↔ Lift r x y := by
  constructor
  · cases x with
    | other => intro h; cases h; exact .other
    | bars x =>
      rw [convert]; cases h : f x <;> intro e <;> cases e
      exact .bars ((ok ..).mp h)
  · intro h; cases h with
    | other => rfl
    | bars h => rw [convert,(ok ..).mpr h]; rfl

-- spec: syntax.any.type
def parse (_ : Site) := Stage.ofDecision (fun xs : List (Arg Bars) => xs.mapM (convert read))
  (Each (Lift Valid)) (fun xs ys => traverse _ _ xs (fun x _ => converted accepted x) ys)

-- spec: syntax.any.type
inductive Output where
  | hidden (value : Hidden)
  | args (xs : List (Arg Callback))

-- spec: syntax.any.type
inductive Interprets : Head → List (Arg Header) → Output → Prop where
  | package : Hides h y → Interprets .preludeAny [.bars h] (.hidden y)
  | ordinary : Each (Lift Declares) xs ys → Interprets (.other i) xs (.args ys)

-- spec: syntax.any.type
def interpret : Head → List (Arg Header) → Except Unit Output
  | .preludeAny,[.bars h] => (hide h).map Output.hidden
  | .preludeAny,_ => .error ()
  | .other _,xs => (xs.mapM (convert callback)).map Output.args

-- spec: syntax.any.type
theorem interpreted (p : Head) (xs : List (Arg Header)) (o : Output) :
    interpret p xs = .ok o ↔ Interprets p xs o := by
  constructor
  · cases p with
    | preludeAny =>
      rcases xs with _|⟨_|h,_|_⟩ <;> try (intro e; cases e; done)
      rw [interpret]
      cases a : hide h <;> intro e <;> cases e
      exact .package ((BarResolve.hidden ..).mp a)
    | other =>
      rw [interpret]
      cases a : xs.mapM (convert callback) <;> intro e <;> cases e
      exact .ordinary ((traverse _ _ xs (fun x _ => converted declared x) _).mp a)
  · intro h; cases h with
    | package a => rw [interpret,(BarResolve.hidden ..).mpr a]; rfl
    | ordinary a =>
      rw [interpret,(traverse _ _ _ (fun x _ => converted declared x) _).mpr a]; rfl

-- spec: syntax.any.type
def stage (p : Head) := Stage.ofDecision (interpret p) (Interprets p) (interpreted p)

-- spec: syntax.any.type
def pipeline (site : Site) (p : Head) := (parse site).thenDo (stage p)

-- spec: syntax.any.type
theorem applied (site : Site) (p : Head) (xs : List (Arg Bars)) (o : Output) :
    (pipeline site p).check xs = .ok o ↔
      ∃ hs, Each (Lift Valid) xs hs ∧ Interprets p hs o := Stage.accepts ..

-- spec: syntax.any.type
theorem same (p : Head) (xs : List (Arg Bars)) :
    (pipeline .expression p).check xs = (pipeline .type p).check xs := rfl

-- spec: syntax.any.type
theorem shape (ok : Interprets .preludeAny xs o) :
    ∃ e es r bs, xs = [.bars ⟨e :: es,some r⟩] ∧
      Each Binds (e :: es) bs ∧ o = .hidden ⟨bs,r⟩ := by
  cases ok with
  | package h => cases h with | group es => exact ⟨_,_,_,_,rfl,es,rfl⟩

-- spec: syntax.any.type
theorem disjoint (a : Interprets .preludeAny xs o) (b : Interprets (.other i) xs o) : False := by
  cases a; cases b

-- spec: syntax.any.type
structure Layer where
  site : Site
  head : Head
  before : List (Arg Bars)
  id : Nat
  after : List (Arg Bars)

-- spec: syntax.any.type
def enclose (l : Layer) (o : Output) : Except Unit (Output × Output) := do
  let parent ← ((pipeline l.site l.head).check
    (l.before ++ .other l.id :: l.after)).mapError fun _ => ()
  return (parent,o)

-- spec: syntax.any.type
def Contains (l : Layer) (o : Output) (pair : Output × Output) :=
  (pipeline l.site l.head).valid (l.before ++ .other l.id :: l.after) pair.1 ∧ pair.2 = o

-- spec: syntax.any.type
theorem enclosed (l : Layer) (o : Output) (pair : Output × Output) :
    enclose l o = .ok pair ↔ Contains l o pair := by
  rcases pair with ⟨p,c⟩
  simp only [enclose,bind_ok,observed_ok,Stage.accepts,pure,Except.pure,
    Except.ok.injEq,Prod.mk.injEq,Contains]
  constructor
  · rintro ⟨_,a,rfl,rfl⟩; exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩; exact ⟨_,a,rfl,rfl⟩

-- spec: syntax.any.type
def nested (l : Layer) (site : Site) (head : Head) :=
  (pipeline site head).thenDo (Stage.ofDecision (enclose l) (Contains l) (enclosed l))

-- spec: syntax.any.type
theorem combined (l : Layer) (site : Site) (head : Head)
    (xs : List (Arg Bars)) (o : Output × Output) :
    (nested l site head).check xs = .ok o ↔
      (pipeline site head).valid xs o.2 ∧
      (pipeline l.site l.head).valid (l.before ++ .other l.id :: l.after) o.1 := by
  rw [Stage.accepts]
  change (∃ x, (pipeline site head).valid xs x ∧ Contains l x o) ↔ _
  constructor
  · rintro ⟨_,a,b,rfl⟩; exact ⟨a,b⟩
  · rintro ⟨a,b⟩; exact ⟨_,a,b,rfl⟩

end Reference.Validity.BarArguments
