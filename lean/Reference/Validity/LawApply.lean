import Reference.Validity.OverrideContract

/-! A resolved logic signature returning a proof. Each argument is
checked at its own type, which may depend on all earlier arguments.
The continuation is the remainder after substitution. It can mention
an earlier proof as well as a value. A is the argument language, T the
types (including proof types), and P the propositions. -/
namespace Reference.Validity.LawApply

-- spec: gen.trait.laws
inductive Telescope (A T P : Type) where
  | conclusion (fact : P)
  | binder (expected : T) (tail : A → Telescope A T P)

variable {A T P E : Type}

-- spec: gen.trait.laws
inductive Applies (typed : A → T → Prop) : Telescope A T P → List A → P → Prop where
  | done : Applies typed (.conclusion fact) [] fact
  | next : typed x ty → Applies typed (rest x) xs fact →
      Applies typed (.binder ty rest) (x :: xs) fact

-- spec: gen.trait.laws
inductive Error (E : Type) where
  | tooFew
  | tooMany
  | argument (e : E)

-- spec: gen.trait.laws
inductive Failure (p : Stage (A × T) Unit E) : Telescope A T P → List A → Error E → Prop where
  | short : Failure p (.binder ty rest) [] .tooFew
  | long : Failure p (.conclusion fact) (x :: xs) .tooMany
  | bad : p.rejects (x,ty) e → Failure p (.binder ty rest) (x :: xs) (.argument e)
  | later : p.valid (x,ty) () → Failure p (rest x) xs e →
      Failure p (.binder ty rest) (x :: xs) e

variable (p : Stage (A × T) Unit E)

-- spec: gen.trait.laws
def accepts (x : A) (ty : T) := p.valid (x,ty) ()

-- spec: gen.trait.laws
def call : Telescope A T P → List A → Except (Error E) P
  | .conclusion fact, [] => .ok fact
  | .conclusion _, _ :: _ => .error .tooMany
  | .binder _ _, [] => .error .tooFew
  | .binder ty rest, x :: xs =>
    match p.check (x,ty) with
    | .ok () => call (rest x) xs
    | .error e => .error (.argument e)

-- spec: gen.trait.laws
theorem applied (s : Telescope A T P) (xs : List A) (fact : P) :
    call p s xs = .ok fact ↔ Applies (accepts p) s xs fact := by
  constructor
  · induction xs generalizing s with
    | nil =>
      cases s with
      | conclusion => intro h; cases h; exact .done
      | binder => intro h; contradiction
    | cons x xs ih =>
      cases s with
      | conclusion => intro h; contradiction
      | binder ty rest =>
        rw [call]
        cases h : p.check (x,ty) with
        | error => intro bad; contradiction
        | ok u => cases u; exact fun ok => .next ((p.accepts ..).mp h) (ih _ ok)
  · intro h
    induction h with
    | done => rfl
    | next h _ ih => rw [call,(p.accepts ..).mpr h]; exact ih

-- spec: gen.trait.laws
theorem failed (s : Telescope A T P) (xs : List A) (e : Error E) :
    call p s xs = .error e ↔ Failure p s xs e := by
  constructor
  · induction xs generalizing s with
    | nil =>
      cases s with
      | conclusion => intro h; contradiction
      | binder => intro h; cases h; exact .short
    | cons x xs ih =>
      cases s with
      | conclusion => intro h; cases h; exact .long
      | binder ty rest =>
        rw [call]
        cases h : p.check (x,ty) with
        | error => intro eq; cases eq; exact .bad ((p.errors ..).mp h)
        | ok u => cases u; exact fun bad => .later ((p.accepts ..).mp h) (ih _ bad)
  · intro h
    induction h with
    | short | long => rfl
    | bad h => rw [call,(p.errors ..).mpr h]
    | later h _ ih => rw [call,(p.accepts ..).mpr h]; exact ih

-- spec: gen.trait.laws
def stage (s : Telescope A T P) : Stage (List A) P (Error E) :=
  ⟨Applies (accepts p) s,Failure p s,call p s,applied p s,failed p s⟩

end Reference.Validity.LawApply
