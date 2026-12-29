import Proverb.CoreSpec.Exec
import Reference.Validity.Stage

/-! Literal payloads and the constant branch of the real Core operand
checker. The width annotation is a prior input to this stage. The raw
payload helper is also used by static initializers, where a string is legal.
The operand judgment excludes that extra case. -/
namespace Reference.Validity.Constant
open Proverb.CoreSpec

variable {Tm LT : Type} {c : Const} {T : CTy Tm LT}

-- spec: core.check.literal core.syntax.types text.lit.str
theorem payload (h : ConstOk c T) : constTy c = .ok T := by
  cases h with
  | unsigned lo hi => simp [constTy, need, lo, hi]; rfl
  | signed pos lo hi => simp [constTy, need, pos, lo, hi]; rfl
  | char ok => simp [constTy, need, ok]; rfl
  | bool | unit => rfl

-- spec: core.check.literal core.syntax.types text.lit.str
theorem classify (c : Const) :
    match (constTy c : Chk (CTy Tm LT)) with
    | .ok T => ConstOk c T ∨ ∃ s, c = .str s ∧ T = .str
    | .error e => e.rule = "core.check.literal" := by
  cases c with
  | str s => exact .inr ⟨s, rfl, rfl⟩
  | unit => exact .inl .unit
  | bool => exact .inl .bool
  | int x w s z =>
    cases s
    · by_cases h : 0 ≤ x ∧ x < 2 ^ w
      · rw [payload (.unsigned h.1 h.2)]
        exact .inl (.unsigned h.1 h.2)
      · simp only [constTy, need, decide_eq_true_eq, h, ↓reduceIte]; rfl
    · by_cases h : 0 < w ∧ -(2 ^ (w - 1)) ≤ x ∧ x < 2 ^ (w - 1)
      · rw [payload (.signed h.1 h.2.1 h.2.2)]
        exact .inl (.signed h.1 h.2.1 h.2.2)
      · simp only [constTy, need, decide_eq_true_eq, h, ↓reduceIte]; rfl
  | char n =>
    by_cases h : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)
    · rw [payload (.char h)]
      exact .inl (.char h)
    · simp only [constTy, need, decide_eq_true_eq, h, ↓reduceIte]; rfl

-- spec: core.check.literal core.syntax.types text.lit.str
theorem payload_iff :
    constTy c = .ok T ↔ ConstOk c T ∨ ∃ s, c = .str s ∧ T = .str := by
  constructor
  · intro eq
    have h := classify (Tm := Tm) (LT := LT) c
    rw [eq] at h
    exact h
  · rintro (h | ⟨s, rfl, rfl⟩)
    · exact payload h
    · rfl

/-- The supported fixed widths and concrete 32- and 64-bit targets.
Constraining the domain here leaves malformed annotations to the target
validator, independently of how the payload is checked. -/
-- spec: core.syntax.types core.check.literal
inductive Resolved (word : Nat) : Const → Prop where
  | fixed : w ∈ [8, 16, 32, 64, 128] → Resolved word (.int x w s false)
  | sized : word = 32 ∨ word = 64 → Resolved word (.int x word s true)
  | bool : Resolved word (.bool b)
  | char : Resolved word (.char n)
  | unit : Resolved word .unit
  | str : Resolved word (.str s)

variable [DecidableEq Tm] [DecidableEq LT]
    (K : Logic Tm LT) (D : Decls Tm LT) (O : Oracle Tm LT) (S : State Tm LT) (g : Gen Tm LT)

-- spec: core.syntax.places core.ctx.unsized core.check.literal
def check (i : {c // Resolved D.usize c}) :=
  ((operand K D O S (.const i.val)).run g).mapError (·.rule)

omit [DecidableEq Tm] [DecidableEq LT] in
/-- Isolate the result of the payload check from the rest of the operand
checker. The continuation is the actual checker code at the call site. -/
-- spec: core.check.literal core.ctx.unsized
private theorem observe (input : Chk (CTy Tm LT))
    (next : CTy Tm LT → M Tm LT (CTy Tm LT × Tm × State Tm LT))
    (same : input = constTy c)
    (step : ∀ U, ((next U).run g).mapError (·.rule) =
      if U.unsized then .error "core.ctx.unsized" else .ok ((U, K.const c, S), g)) :
    (((do let t ← input; next t) : M Tm LT _).run g).mapError (·.rule) =
      match (constTy c : Chk (CTy Tm LT)) with
      | .error e => .error e.rule
      | .ok U => if U.unsized then .error "core.ctx.unsized" else .ok ((U, K.const c, S), g) := by
  rw [← same]
  cases input with
  | error => rfl
  | ok U => exact step U

/-- The executable operation has exactly one payload decision on resolved
types, followed by the unsized check. The observable error is its rule ID. -/
-- spec: core.syntax.places core.ctx.unsized core.check.literal
theorem result (i : {c // Resolved D.usize c}) :
    check K D O S g i =
      match (constTy i.val : Chk (CTy Tm LT)) with
      | .error e => .error e.rule
      | .ok T => if T.unsized then .error "core.ctx.unsized" else .ok ((T, K.const i.val, S), g) := by
  rcases i with ⟨c, h⟩
  unfold check
  rw [operand]
  apply observe
  · generalize D.usize = word at h ⊢
    cases h with
    | fixed widths =>
      simp at widths
      rcases widths with _ | _ | _ | _ | _ <;> subst_vars <;> rfl
    | sized words => rcases words with rfl | rfl <;> rfl
    | _ => rfl
  · intro U
    cases U <;> rfl

omit [DecidableEq Tm] [DecidableEq LT] in
-- spec: core.syntax.places core.ctx.unsized
private theorem sized (h : ConstOk c T) : T.unsized = false := by
  cases h <;> rfl

-- spec: core.syntax.places core.check.literal core.ctx.unsized
def Valid (i : {c // Resolved D.usize c})
    (out : (CTy Tm LT × Tm × State Tm LT) × Gen Tm LT) : Prop :=
  ConstOk i.val out.1.1 ∧ out.1.2.1 = K.const i.val ∧ out.1.2.2 = S ∧ out.2 = g

-- spec: core.syntax.places core.check.literal core.ctx.unsized
theorem accepts (i : {c // Resolved D.usize c}) (out) :
    check K D O S g i = .ok out ↔ Valid K D S g i out := by
  rcases out with ⟨⟨U, t, S'⟩, g'⟩
  rw [result]
  constructor
  · cases h : (constTy i.val : Chk (CTy Tm LT)) with
    | error => simp
    | ok V =>
      rcases payload_iff.mp h with ok | ⟨_, _, rfl⟩
      · simp only [sized ok, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
        intro eq
        cases eq
        exact ⟨ok, rfl, rfl, rfl⟩
      · simp [CTy.unsized]
  · rintro ⟨ok, ht, hs, hg⟩
    change ConstOk i.val U at ok
    change t = _ at ht
    change S' = _ at hs
    change g' = _ at hg
    rw [payload ok, ht, hs, hg]
    simp [sized ok]

-- spec: core.ctx.unsized core.check.literal core.syntax.types
def Reason : Const → String
  | .str _ => "core.ctx.unsized"
  | _ => "core.check.literal"

-- spec: core.ctx.unsized core.check.literal core.syntax.types
theorem errors (i : {c // Resolved D.usize c}) (code : String) :
    check K D O S g i = .error code ↔
      (∀ U : CTy Tm LT, ¬ ConstOk i.val U) ∧ code = Reason i.val := by
  have bad (r : String) (err : check K D O S g i = .error r) :
      (∀ U : CTy Tm LT, ¬ ConstOk i.val U) ∧ r = Reason i.val := by
    have denied : ∀ U : CTy Tm LT, ¬ ConstOk i.val U := by
      intro U ok
      have yes := (accepts K D O S g i ((U, K.const i.val, S), g)).mpr ⟨ok, rfl, rfl, rfl⟩
      rw [yes] at err
      contradiction
    refine ⟨denied, ?_⟩
    rw [result] at err
    cases h : (constTy i.val : Chk (CTy Tm LT)) with
    | error e =>
      have rule := classify (Tm := Tm) (LT := LT) i.val
      rw [h] at rule err
      have eq : e.rule = r := Except.error.inj err
      rw [← eq, show e.rule = _ from rule]
      cases hh : i.val <;> try rfl
      rw [hh] at h
      contradiction
    | ok V =>
      rcases payload_iff.mp h with ok | ⟨_, eq, rfl⟩
      · exact False.elim (denied V ok)
      · rw [h] at err
        rw [eq]
        exact (Except.error.inj err).symm
  refine ⟨bad code, ?_⟩
  rintro ⟨no, rfl⟩
  cases h : check K D O S g i with
  | error e => rw [(bad e h).2]
  | ok out => exact False.elim (no _ ((accepts ..).mp h).1)

-- spec: core.syntax.places core.check.literal core.ctx.unsized
def stage : Stage {c // Resolved D.usize c}
    ((CTy Tm LT × Tm × State Tm LT) × Gen Tm LT) String where
  check := check K D O S g
  valid := Valid K D S g
  rejects i code := (∀ U : CTy Tm LT, ¬ ConstOk i.val U) ∧ code = Reason i.val
  accepts := accepts K D O S g
  errors := errors K D O S g

omit [DecidableEq LT] in
-- spec: core.syntax.places core.check.literal
theorem declarative (_resolved : Resolved D.usize c) (t : Tm) (S' : State Tm LT) :
    OperandOk K D S (.const c) T t S' ↔ ConstOk c T ∧ t = K.const c ∧ S' = S := by
  constructor
  · intro step
    cases step
    exact ⟨by assumption, rfl, rfl⟩
  · rintro ⟨ok, rfl, rfl⟩
    apply OperandOk.const <;> first
    | exact ok
    | generalize D.usize = word at _resolved ⊢
      cases _resolved with
      | fixed widths =>
        simp at widths
        rcases widths with _ | _ | _ | _ | _ <;> subst_vars <;> rfl
      | sized words => rcases words with rfl | rfl <;> rfl
      | _ => rfl

-- spec: core.syntax.places core.check.literal
theorem agrees (i : {c // Resolved D.usize c}) (U : CTy Tm LT) (t : Tm)
    (S' : State Tm LT) (g' : Gen Tm LT) :
    check K D O S g i = .ok ((U, t, S'), g') ↔
      OperandOk K D S (.const i.val) U t S' ∧ g' = g := by
  rw [accepts, declarative K D S i.property]
  simp [Valid, and_assoc]

end Reference.Validity.Constant
