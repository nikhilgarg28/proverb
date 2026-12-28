import Reference.Validity.Transform

/-! A typing-stage contract exercised on a small resolved expression language.
The single callee has signature (Bool) → Bool. A byte literal has an explicit
u8 suffix. Tuples give the scheduler independent and dependent work. -/
namespace PartialTypingTests
open Reference.Validity

inductive Ty where
  | bool | u8 | pair (left right : Ty)
  deriving DecidableEq

inductive Literal where
  | flag (value : Bool) | byte (value : Nat)
  deriving DecidableEq

inductive Tree (slot : Type) where
  | lit (value : Literal) (ann : slot)
  | call (arg : Tree slot) (ann : slot)
  | pair (left right : Tree slot) (ann : slot)
  deriving DecidableEq

def Tree.root : Tree α → α
  | .lit _ a | .call _ a | .pair _ _ a => a

def Tree.mapSlots (f : α → β) : Tree α → Tree β
  | .lit l a => .lit l (f a)
  | .call x a => .call (x.mapSlots f) (f a)
  | .pair l r a => .pair (l.mapSlots f) (r.mapSlots f) (f a)

/-- Closing changes only the slot representation. Typing rules justify what
was written in the slots before a state may hand this tree to the next stage. -/
def Tree.seal : Tree (Option Ty) → Option (Tree Ty)
  | .lit l a => return .lit l (← a)
  | .call x a => return .call (← x.seal) (← a)
  | .pair l r a => return .pair (← l.seal) (← r.seal) (← a)

theorem seal_iff (p : Tree (Option Ty)) (t : Tree Ty) :
    p.seal = some t ↔ p = t.mapSlots some := by
  induction p generalizing t with
  | lit v a => cases a <;> cases t <;> simp [Tree.mapSlots, Tree.seal, eq_comm]
  | call x a ih =>
    cases a <;> cases t <;> simp [Tree.seal, Tree.mapSlots, Option.bind_eq_some_iff, ih] <;> grind
  | pair l r a il ir =>
    cases a <;> cases t <;> simp [Tree.seal, Tree.mapSlots, Option.bind_eq_some_iff, il, ir] <;> grind

/-- A done subtree stores all its annotations. The root of every other
constructor is still unknown. This frontier avoids repeatedly walking a
finished subtree to decide whether a parent rule can fire. -/
inductive Work where
  | lit (value : Literal)
  | call (arg : Work)
  | pair (left right : Work)
  | done (tree : Tree Ty)

def seed : Tree Unit → Work
  | .lit l _ => .lit l
  | .call x _ => .call (seed x)
  | .pair l r _ => .pair (seed l) (seed r)

def annotated : Work → Tree (Option Ty)
  | .done t => t.mapSlots some
  | .lit l => .lit l none
  | .call x => .call (annotated x) none
  | .pair l r => .pair (annotated l) (annotated r) none

theorem starts_unknown (input : Tree Unit) :
    annotated (seed input) = input.mapSlots (fun _ => none) := by
  induction input <;> simp [seed, annotated, Tree.mapSlots, *]

inductive Code where
  | P0207 | P0200
  deriving DecidableEq

inductive Refine : Work → Work → Prop where
  | flag : Refine (.lit (.flag b)) (.done (.lit (.flag b) .bool))
  | byte (fits : n < 256) : Refine (.lit (.byte n)) (.done (.lit (.byte n) .u8))
  | call (argType : t.root = .bool) : Refine (.call (.done t)) (.done (.call t .bool))
  | pair : Refine (.pair (.done l) (.done r)) (.done (.pair l r (.pair l.root r.root)))
  | arg (h : Refine x y) : Refine (.call x) (.call y)
  | left (h : Refine x y) : Refine (.pair x r) (.pair y r)
  | right (h : Refine x y) : Refine (.pair l x) (.pair l y)

/-- Only a witnessed out-of-range literal or a known argument type mismatch
can produce a diagnostic. Context rules locate that error in the program. -/
inductive Fault : Work → Code → Prop where
  | range (h : 256 ≤ n) : Fault (.lit (.byte n)) .P0207
  | mismatch (h : t.root ≠ .bool) : Fault (.call (.done t)) .P0200
  | arg (h : Fault x e) : Fault (.call x) e
  | left (h : Fault x e) : Fault (.pair x r) e
  | right (h : Fault x e) : Fault (.pair l x) e

abbrev State := Except Code Work

inductive Step : State → State → Prop where
  | refine (h : Refine x y) : Step (.ok x) (.ok y)
  | report (h : Fault x code) : Step (.ok x) (.error code)

inductive Final : State → Option (Tree Ty) → Prop where
  | accept : Final (.ok (.done tree)) (some tree)
  | reject : Final (.error code) none

def meaning : Work → Option (Tree Ty)
  | .done t => some t
  | .lit (.flag b) => some (.lit (.flag b) .bool)
  | .lit (.byte n) => if n < 256 then some (.lit (.byte n) .u8) else none
  | .call x => do
    let t ← meaning x
    if t.root = .bool then some (.call t .bool) else none
  | .pair l r => do
    let a ← meaning l
    let b ← meaning r
    return .pair a b (.pair a.root b.root)

theorem refine_preserves (h : Refine x y) : meaning x = meaning y := by
  induction h <;> simp [meaning, *]

theorem fault_rejects (h : Fault x e) : meaning x = none := by
  induction h with
  | range h => simp [meaning, Nat.not_lt.mpr h]
  | mismatch h => simp [meaning, h]
  | arg _ ih => simp [meaning, ih]
  | left _ ih => simp [meaning, ih]
  | @right _ _ l _ ih => cases h : meaning l <;> simp [meaning, h, ih]

def holes : Work → Nat
  | .done _ => 0
  | .lit _ => 1
  | .call x => holes x + 1
  | .pair l r => holes l + holes r + 1

theorem fills_one (h : Refine x y) : holes x = holes y + 1 := by
  induction h <;> simp [holes, *] <;> omega

theorem progress (w : Work) :
    (∃ t, w = .done t) ∨ (∃ next, Refine w next) ∨ (∃ code, Fault w code) := by
  induction w with
  | done t => exact .inl ⟨t, rfl⟩
  | lit l =>
    cases l with
    | flag _ => exact .inr (.inl ⟨_, .flag⟩)
    | byte n =>
      by_cases h : n < 256
      · exact .inr (.inl ⟨_, .byte h⟩)
      · exact .inr (.inr ⟨_, .range (Nat.le_of_not_lt h)⟩)
  | call _ ih =>
    rcases ih with ⟨t, rfl⟩ | ⟨_, step⟩ | ⟨_, err⟩
    · by_cases h : t.root = .bool
      · exact .inr (.inl ⟨_, .call h⟩)
      · exact .inr (.inr ⟨_, .mismatch h⟩)
    · exact .inr (.inl ⟨_, .arg step⟩)
    · exact .inr (.inr ⟨_, .arg err⟩)
  | pair _ _ il ir =>
    rcases il with ⟨_, rfl⟩ | ⟨_, step⟩ | ⟨_, err⟩
    · rcases ir with ⟨_, rfl⟩ | ⟨_, step⟩ | ⟨_, err⟩
      · exact .inr (.inl ⟨_, .pair⟩)
      · exact .inr (.inl ⟨_, .right step⟩)
      · exact .inr (.inr ⟨_, .right err⟩)
    · exact .inr (.inl ⟨_, .left step⟩)
    · exact .inr (.inr ⟨_, .left err⟩)

def rank : State → Nat
  | .ok w => holes w + 1
  | .error _ => 0

def contract : Normalization Step Final where
  meaning := fun | .ok w => meaning w | .error _ => none
  smaller t s := rank t < rank s
  wellFounded := (measure rank).wf
  preserves h := by cases h with
    | refine h => exact refine_preserves h
    | report h => exact fault_rejects h
  decreases h := by cases h with
    | refine h => simp [rank, fills_one h]
    | report h => simp [rank]
  reads h := by cases h <;> rfl
  stops h _ step := by
    cases h with
    | accept => cases step with
      | refine h => cases h
      | report h => cases h
    | reject => cases step
  progress s := by
    cases s with
    | error _ => exact .inl ⟨_, .reject⟩
    | ok w =>
      rcases progress w with ⟨_, rfl⟩ | ⟨_, step⟩ | ⟨_, err⟩
      · exact .inl ⟨_, .accept⟩
      · exact .inr ⟨_, .refine step⟩
      · exact .inr ⟨_, .report err⟩

/-- Declarative typing for this fragment, independent of step order and meaning.
The output retains the original literal, callee and tuple operand order. -/
inductive Typed : Tree Unit → Tree Ty → Prop where
  | flag : Typed (.lit (.flag b) ()) (.lit (.flag b) .bool)
  | byte (fits : n < 256) : Typed (.lit (.byte n) ()) (.lit (.byte n) .u8)
  | call (arg : Typed x t) (argType : t.root = .bool) : Typed (.call x ()) (.call t .bool)
  | pair (left : Typed l a) (right : Typed r b) :
      Typed (.pair l r ()) (.pair a b (.pair a.root b.root))

theorem meaning_iff_typed (src : Tree Unit) (t : Tree Ty) :
    meaning (seed src) = some t ↔ Typed src t := by
  constructor
  · induction src generalizing t with
    | lit l _ =>
      cases l with
      | flag b => intro h; simp [seed, meaning] at h; subst t; exact .flag
      | byte n =>
        by_cases h : n < 256 <;> simp [seed, meaning, h]
        intro eq; subst t; exact .byte h
    | call x _ ih =>
      cases arg : meaning (seed x) with
      | none => simp [seed, meaning, arg]
      | some a =>
        by_cases h : a.root = .bool <;> simp [seed, meaning, arg, h]
        intro eq; subst t; exact .call (ih _ arg) h
    | pair l r _ il ir =>
      cases a : meaning (seed l) <;> cases b : meaning (seed r) <;> simp [seed, meaning, a, b]
      intro eq; subst t; exact .pair (il _ a) (ir _ b)
  · intro derivation
    induction derivation <;> simp [seed, meaning, *]

theorem accepts_iff_typed :
    Steps Step (.ok (seed src)) (.ok (.done t)) ↔ Typed src t := by
  rw [← meaning_iff_typed]
  constructor
  · intro path; exact contract.preserves_steps path
  · intro valid
    obtain ⟨s, path, final⟩ := contract.finishes (.ok (seed src))
    change Final s (meaning (seed src)) at final
    rw [valid] at final
    cases final
    exact path

/-- An error may be reported only when its particular cause occurs in the
input. Both causes can hold in different children of the same tuple. -/
def hasFault : Work → Code → Prop
  | .lit (.byte n), e => e = .P0207 ∧ 256 ≤ n
  | .call x, e => hasFault x e ∨ (e = .P0200 ∧ ∃ t, meaning x = some t ∧ t.root ≠ .bool)
  | .pair l r, e => hasFault l e ∨ hasFault r e
  | _, _ => False

theorem keeps_fault (h : Refine x y) (e : Code) : hasFault y e → hasFault x e := by
  induction h with
  | arg step ih => exact fun err => err.imp ih (by rw [refine_preserves step]; exact id)
  | left _ ih => exact fun err => err.imp_left ih
  | right _ ih => exact fun err => err.imp_right ih
  | _ => simp [hasFault]

theorem fault_witness (h : Fault w e) : hasFault w e := by
  induction h with
  | range fits => exact ⟨rfl, fits⟩
  | mismatch bad => exact .inr ⟨rfl, _, rfl, bad⟩
  | arg _ ih => exact .inl ih
  | left _ ih => exact .inl ih
  | right _ ih => exact .inr ih

def allowedDiagnostic : State → Code → Prop
  | .ok w, e => hasFault w e
  | .error actual, e => actual = e

theorem trace_fault (path : Steps Step s t) (atEnd : allowedDiagnostic t e) :
    allowedDiagnostic s e := by
  induction path with
  | refl => exact atEnd
  | next h _ ih =>
    have later := ih atEnd
    cases h with
    | refine refine => exact keeps_fault refine _ later
    | report fail => cases later; exact fault_witness fail

theorem reported_fault (path : Steps Step (.ok (seed src)) (.error e)) : hasFault (seed src) e :=
  trace_fault path rfl

theorem same_program (left : Steps Step (.ok (seed input)) (.ok (.done a)))
    (right : Steps Step (.ok (seed input)) (.ok (.done b))) : a = b :=
  Option.some.inj (contract.unique_outcome left right .accept .accept)

theorem no_mixed_verdict (yes : Steps Step (.ok (seed input)) (.ok (.done tree)))
    (no : Steps Step (.ok (seed input)) (.error code)) : False := by
  cases contract.unique_outcome yes no .accept .reject

-- Successful sealing preserves every annotation: (true, wantsBool(false)).
example :
    let src := Tree.pair (.lit (.flag true) ()) (.call (.lit (.flag false) ()) ()) ()
    let tree := Tree.pair (.lit (.flag true) .bool) (.call (.lit (.flag false) .bool) .bool) (.pair .bool .bool)
    Steps Step (.ok (seed src)) (.ok (.done tree)) ∧ (annotated (.done tree)).seal = some tree :=
  ⟨accepts_iff_typed.mpr (.pair .flag (.call .flag rfl)), (seal_iff ..).mpr rfl⟩

-- Two independent errors in (300u8, wantsBool(1u8)).
example :
    let w := seed (.pair (.lit (.byte 300) ()) (.call (.lit (.byte 1) ()) ()) ())
    Steps Step (.ok w) (.error .P0207) ∧ Steps Step (.ok w) (.error .P0200) := by
  exact ⟨.next (.report (.left (.range (by decide)))) .refl,
    .next (.refine (.right (.arg (.byte (by decide)))))
      (.next (.report (.right (.mismatch (by decide)))) .refl)⟩

/-- An address is independent of the current partial annotations. A stale
address or an unfinished child blocks the attempted application. -/
inductive Site where
  | root | arg (atArg : Site) | left (atLeft : Site) | right (atRight : Site)

-- schedule: Source typing | node address (root, argument, left, right)
-- spec: types.primitive types.literal.range types.tuple fn.decl
def applySite : Site → Work → Change Work Code
  -- site-case: flag | types.primitive
  | .root, .lit (.flag b) => .advance (.done (.lit (.flag b) .bool))
  -- site-case: byte | types.primitive types.literal.range
  | .root, .lit (.byte n) =>
    if n < 256 then .advance (.done (.lit (.byte n) .u8)) else .reject .P0207
  -- site-case: call | fn.decl
  | .root, .call (.done t) =>
    if t.root = .bool then .advance (.done (.call t .bool)) else .reject .P0200
  -- site-case: pair | types.tuple
  | .root, .pair (.done a) (.done b) => .advance (.done (.pair a b (.pair a.root b.root)))
  | .arg p, .call x => (applySite p x).map Work.call
  | .left p, .pair l r => (applySite p l).map (fun x => .pair x r)
  | .right p, .pair l r => (applySite p r).map (fun x => .pair l x)
  | _, _ => .blocked

private def Legal (w : Work) : Change Work Code → Prop
  | .advance t => Refine w t
  | .reject e => Fault w e
  | .blocked => True

private theorem liftLegal (h : Legal x delta)
    (step : ∀ {y}, Refine x y → Refine (f x) (f y))
    (err : ∀ {e}, Fault x e → Fault (f x) e) : Legal (f x) (delta.map f) := by
  cases delta with
  | blocked => trivial
  | advance _ => exact step h
  | reject _ => exact err h

theorem site_legal (pos : Site) (w : Work) : Legal w (applySite pos w) := by
  induction pos generalizing w with
  | root =>
    cases w with
    | done _ => trivial
    | lit l =>
      cases l with
      | flag _ => exact Refine.flag
      | byte n =>
        by_cases h : n < 256 <;> simp [applySite, Legal, h]
        · exact .byte h
        · exact .range (Nat.le_of_not_lt h)
    | call x =>
      cases x <;> try trivial
      rename_i t
      by_cases h : t.root = .bool <;> simp [applySite, Legal, h]
      · exact .call h
      · exact .mismatch h
    | pair l r => cases l <;> cases r <;> first | trivial | exact Refine.pair
  | arg p ih => cases w <;> first | trivial | exact liftLegal (ih _) Refine.arg Fault.arg
  | left p ih => cases w <;> first | trivial | exact liftLegal (ih _) Refine.left Fault.left
  | right p ih => cases w <;> first | trivial | exact liftLegal (ih _) Refine.right Fault.right

theorem refine_site (h : Refine w v) : ∃ p, applySite p w = .advance v := by
  induction h with
  | flag => exact ⟨.root, rfl⟩
  | byte h => exact ⟨.root, by simp [applySite, h]⟩
  | call h => exact ⟨.root, by simp [applySite, h]⟩
  | pair => exact ⟨.root, rfl⟩
  | arg _ ih => obtain ⟨p, h⟩ := ih; exact ⟨.arg p, by simp [applySite, h, Change.map]⟩
  | left _ ih => obtain ⟨p, h⟩ := ih; exact ⟨.left p, by simp [applySite, h, Change.map]⟩
  | right _ ih => obtain ⟨p, h⟩ := ih; exact ⟨.right p, by simp [applySite, h, Change.map]⟩

theorem fault_site (h : Fault w e) : ∃ p, applySite p w = .reject e := by
  induction h with
  | range h => exact ⟨.root, by simp [applySite, Nat.not_lt.mpr h]⟩
  | mismatch h => exact ⟨.root, by simp [applySite, h]⟩
  | arg _ ih => obtain ⟨p, h⟩ := ih; exact ⟨.arg p, by simp [applySite, h, Change.map]⟩
  | left _ ih => obtain ⟨p, h⟩ := ih; exact ⟨.left p, by simp [applySite, h, Change.map]⟩
  | right _ ih => obtain ⟨p, h⟩ := ih; exact ⟨.right p, by simp [applySite, h, Change.map]⟩

theorem fires_iff (s t : State) : Fires applySite s t ↔ Step s t := by
  constructor
  · cases s with
    | error _ => exact False.elim
    | ok w =>
      rintro ⟨p, edge⟩
      have valid := site_legal p w
      cases h : applySite p w <;> rw [h] at valid edge <;> cases edge
      · exact .refine valid
      · exact .report valid
  · intro step
    cases step with
    | refine h => obtain ⟨p, eq⟩ := refine_site h; exact ⟨p, by simp [eq, Change.next]⟩
    | report h => obtain ⟨p, eq⟩ := fault_site h; exact ⟨p, by simp [eq, Change.next]⟩

def system : ScheduledRules Site Work (Tree Ty) Code where
  apply := applySite
  finish := fun | .done tree => some tree | _ => none
  meaning := meaning
  fault := hasFault
  rank := holes
  advance := by
    intro site s t h
    have valid := site_legal site s
    rw [h] at valid
    exact ⟨refine_preserves valid, by rw [fills_one valid]; omega, keeps_fault valid⟩
  reject := by
    intro site s e h
    have valid := site_legal site s
    rw [h] at valid
    exact ⟨fault_rejects valid, fault_witness valid⟩
  finished := by
    intro s o h
    cases s <;> cases h
    exact ⟨rfl, fun site => by cases site <;> rfl⟩
  progress := by
    intro s openSlot
    rcases progress s with ⟨_,rfl⟩ | ⟨_,step⟩ | ⟨_,err⟩
    · cases openSlot
    · obtain ⟨p,eq⟩ := refine_site step; exact ⟨p,by simp [eq]⟩
    · obtain ⟨p,eq⟩ := fault_site err; exact ⟨p,by simp [eq]⟩

theorem scheduled_accepts :
    Steps (Fires applySite) (.ok (seed src)) (.ok (.done t)) ↔ Typed src t :=
  ⟨fun path => accepts_iff_typed.mp (path.mono (fun h => (fires_iff ..).mp h)),
   fun valid => (accepts_iff_typed.mpr valid).mono (fun h => (fires_iff ..).mpr h)⟩

theorem scheduled_diagnostic (path : Steps (Fires applySite) (.ok (seed src)) (.error code)) :
    hasFault (seed src) code := system.reported path

end PartialTypingTests
