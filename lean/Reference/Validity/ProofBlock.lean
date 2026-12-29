import Reference.Validity.ProofBoundary

/-! Resolved proof expressions. A binding pushes its statement at
index zero for the body only. Calls name the exact proof operands.
Earlier ordinary assumptions are the initial stack. An exit checks
the one outgoing statement, with dependencies retained separately
by the opening stage. -/
namespace Reference.Validity.ProofBlock
open EquationPattern EquationValue ProofBoundary SignatureCall
open WrittenConversion (Mode elaborate)
open WrittenEquality (Pair)

-- spec: logic.unfold.scope logic.eq.use
inductive Arguments (facts : List Expr) : List Nat → List Expr → Prop where
  | nil : Arguments facts [] []
  | cons : facts[i]? = some e → Arguments facts js es →
      Arguments facts (i :: js) (e :: es)

-- spec: logic.unfold.scope logic.eq.use
def arguments (facts : List Expr) : List Nat → Option (List Expr)
  | [] => some []
  | i :: js => facts[i]?.bind fun x => (arguments facts js).map (x :: ·)

-- spec: logic.unfold.scope logic.eq.use
theorem resolved (facts : List Expr) (ids : List Nat) (args : List Expr) :
    arguments facts ids = some args ↔ Arguments facts ids args := by
  constructor
  · induction ids generalizing args with
    | nil => intro eq; cases Option.some.inj eq; exact .nil
    | cons i ids ih =>
      rw [arguments,Option.bind_eq_some_iff]
      rintro ⟨x,h,yes⟩
      obtain ⟨xs,ok,rfl⟩ := Option.map_eq_some_iff.mp yes
      exact .cons h (ih _ ok)
  · intro h
    induction h with
    | nil => rfl
    | cons yes _ ih => simp [arguments,yes,ih]

-- spec: logic.unfold.scope logic.eq.use
theorem from_stack (facts : List Expr) (ids : List Nat) (args : List Expr)
    (a : Arguments facts ids args) : ∀ q ∈ args, q ∈ facts := by
  induction a with
  | nil => simp
  | cons mem _ ih =>
    intro q h
    rcases List.mem_cons.mp h with rfl|tail
    · exact List.mem_of_getElem? mem
    · exact ih _ tail

-- spec: logic.unfold.scope
inductive Term where
  | take (index : Nat)
  | equation (p : Pair)
  | call (l : Lemma) (ids : List Nat)
  | bind (value body : Term)
  | exit (b : Boundary) (body : Term)

-- spec: logic.unfold.scope
inductive Proves (f : Frame) : List Expr → Term → Expr → Prop where
  | take : facts[i]? = some x → Proves f facts (.take i) x
  | equation : WrittenCheck.Valid f p m →
      Proves f facts (.equation p)
        (same (PublishedOpening.expand m.left).1 (PublishedOpening.expand m.right).1)
  | call : Arguments facts ids args → Applies l args out → Proves f facts (.call l ids) out
  | bind : Proves f facts a x → Proves f (x :: facts) body y →
      Proves f facts (.bind a body) y
  | exit : Proves f facts body x → Allowed b x → Proves f facts (.exit b body) x

-- spec: logic.unfold.scope
def eval (f : Frame) (mode : Mode) (facts : List Expr) : Term → Option Expr
  | .take i => facts[i]?
  | .equation p => (elaborate f mode .hole p).toOption.map fun o => same o.left o.right
  | .call l ids => (arguments facts ids).bind fun args => (invoke l args).toOption
  | .bind v body => (eval f mode facts v).bind fun x => eval f mode (x :: facts) body
  | .exit b body => (eval f mode facts body).bind fun x => (leave b x).toOption

-- spec: logic.unfold.scope
theorem proves (f : Frame) (mode : Mode) (facts : List Expr) (t : Term) (q : Expr) :
    eval f mode facts t = some q ↔ Proves f facts t q := by
  have result {A E : Type} (v : Except E A) (a : A) : v.toOption = some a ↔ v = .ok a := by
    cases v <;> simp [Except.toOption]
  constructor
  · induction t generalizing facts q with
    | take => exact Proves.take
    | equation p =>
      rw [eval,Option.map_eq_some_iff]
      rintro ⟨o,h,rfl⟩
      obtain ⟨m,ok,rfl,_⟩ := (WrittenConversion.accepted ..).mp ((result ..).mp h)
      exact .equation ok
    | call l ids =>
      rw [eval,Option.bind_eq_some_iff]
      rintro ⟨xs,h,g⟩
      exact .call ((resolved ..).mp h) ((applied ..).mp ((result ..).mp g))
    | bind a b l r =>
      rw [eval,Option.bind_eq_some_iff]
      rintro ⟨x,h,g⟩
      exact .bind (l _ _ h) (r _ _ g)
    | exit b body ih =>
      rw [eval,Option.bind_eq_some_iff]
      rintro ⟨x,h,g⟩
      obtain ⟨allowed,rfl⟩ := (leaves ..).mp ((result ..).mp g)
      exact .exit (ih _ _ h) allowed
  · intro h
    induction h with
    | take yes => exact yes
    | equation valid =>
      rw [eval,elaborate,(WrittenCheck.accepted ..).mpr valid]
      rfl
    | call args ok =>
      rw [eval,(resolved ..).mpr args]
      exact (result ..).mpr ((applied ..).mpr ok)
    | bind _ _ l r => rw [eval,l]; exact r
    | exit _ ok ih =>
      rw [eval,ih]
      exact (result ..).mpr ((leaves ..).mpr ⟨ok,rfl⟩)

-- spec: logic.unfold.scope
def run (f : Frame) (mode : Mode) (facts : List Expr) (t : Term) : Except Unit Expr :=
  match eval f mode facts t with
  | none => .error ()
  | some e => .ok e

-- spec: logic.unfold.scope
theorem accepted (f : Frame) (mode : Mode) (facts : List Expr) (t : Term) (q : Expr) :
    run f mode facts t = .ok q ↔ Proves f facts t q := by
  rw [run,← proves _ mode]
  cases eval f mode facts t <;> simp

-- spec: logic.unfold.scope
theorem rejected (f : Frame) (mode : Mode) (facts : List Expr) (t : Term) (e : Unit) :
    run f mode facts t = .error e ↔ ¬ ∃ q, Proves f facts t q := by
  cases e
  simp only [run,← proves _ mode]
  cases eval f mode facts t <;> simp

-- spec: logic.unfold.scope
def stage (f : Frame) (mode : Mode) (facts : List Expr) : Stage Term Expr Unit :=
  ⟨Proves f facts,fun t _ => ¬ ∃ q, Proves f facts t q,run f mode facts,
    accepted f mode facts,rejected f mode facts⟩

-- spec: logic.unfold.scope
theorem modes (f : Frame) (facts : List Expr) (t : Term) :
    run f .transparent facts t = run f .sealed facts t := by
  cases h : run f .transparent facts t with
  | error => exact ((rejected ..).mpr ((rejected ..).mp h)).symm
  | ok => exact ((accepted ..).mpr ((accepted ..).mp h)).symm

end Reference.Validity.ProofBlock
