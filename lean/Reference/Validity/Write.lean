import Reference.Validity.Traversal
import Proverb.CoreSpec.Kernel

/-! Symbolic writes to Core places. The declarations distinguish enums
from unions, and the oracle must decide the sibling-dependency predicate.
The path judgment is independent of the recursive implementation. -/
namespace Reference.Validity.Write
open Proverb.CoreSpec

variable {Tm LT : Type} {D : Decls Tm LT} {O : Oracle Tm LT} (K : Logic Tm LT)

-- spec: core.check.call.part core.syntax.decls
structure Context (D : Decls Tm LT) (O : Oracle Tm LT) : Prop where
  dependency : ∀ T f, O.dependedOn T f = true ↔ D.dependedOn T f
  distinct : ∀ T vs us, D.variants T = some vs → D.union T = some us → False

variable (ctx : Context D O) {T U : CTy Tm LT} {π : List (RProj Tm)}
    {c new out : Content Tm LT}

-- spec: core.check.element core.check.call.part
theorem elements : elemTy T = some U ↔ ∃ t n, K.elems T t = some (U, n) := by
  cases T <;> simp [elemTy, Logic.elems] <;> exact ⟨fun eq => ⟨K.var "", eq⟩, fun ⟨_, h⟩ => h⟩

include ctx in
-- spec: core.check.call.part core.check.case
theorem payload {v : String} {us : List (CTy Tm LT)} :
    payloadOf D T v = some us ↔
      ∃ vs, (D.variants T = some vs ∨ D.union T = some vs) ∧ vs.lookup v = some us := by
  cases h : D.variants T with
  | none => cases k : D.union T <;> simp [payloadOf, h, k]
  | some vs =>
    cases k : D.union T with
    | none => simp [payloadOf, h]
    | some us => exact False.elim (ctx.distinct T vs us h k)

include ctx in
-- spec: core.check.call.part
theorem through_complete (h : Through K D T π) : through D O T π = true := by
  induction h with
  | nil => rfl
  | field found lookup free _ ih =>
    simp [through, found, lookup, ih, ← Bool.not_eq_true, ctx.dependency, free]
  | elem eq _ ih =>
    simp [through, (elements K).mpr ⟨_, _, eq⟩, ih]
  | range eq _ ih =>
    simp [through, (elements K).mpr ⟨_, _, eq⟩, ih]
  | payload vs lookup _ ih =>
    simp [through, (payload ctx).mpr ⟨_, vs, lookup⟩, ih]

include ctx in
-- spec: core.check.call.part
theorem through_sound (h : through D O T π = true) : Through K D T π := by
  induction π generalizing T with
  | nil => exact .nil
  | cons j π ih =>
    cases j with
    | field f =>
      rw [through] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ctx.dependency] at h
      exact .field (by assumption) (by assumption) h.1 (ih h.2)
    | elem i =>
      rw [through] at h
      split at h <;> try contradiction
      rename_i eq
      obtain ⟨t, n, el⟩ := (elements K).mp eq
      exact .elem el (ih h)
    | range lo hi =>
      rw [through] at h
      split at h <;> try contradiction
      rename_i eq
      obtain ⟨t, n, el⟩ := (elements K).mp eq
      exact .range el (ih h)
    | payload v =>
      rw [through] at h
      split at h <;> try contradiction
      rename_i eq
      obtain ⟨vs, hv, lookup⟩ := (payload ctx).mp eq
      exact .payload hv lookup (ih h)
    | any => contradiction

-- spec: core.syntax.decls
private theorem uniqueName {α : Type} {xs : List α} {f : α → String} {x y : α}
    (h : (xs.map f).Nodup) (a : x ∈ xs) (b : y ∈ xs) (eq : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.mem_cons] at a b
    rcases a with rfl | a <;> rcases b with rfl | b
    · rfl
    · exact False.elim (h.1 (eq.symm ▸ List.mem_map_of_mem b))
    · exact False.elim (h.1 (eq ▸ List.mem_map_of_mem a))
    · exact ih h.2 a b

open Kernel in
-- spec: core.syntax.decls core.check.call.part
theorem kernelContext (P : Program) (unique : (P.enums.map EnumDecl.name).Nodup) :
    Context (decls P) (oracle P) where
  dependency _ _ := Iff.rfl
  distinct T vs us hv hu := by
    cases T <;> try contradiction
    simp only [decls, bind, Option.bind_eq_some_iff] at hv hu
    obtain ⟨e, found, _⟩ := hv
    obtain ⟨u, other, _⟩ := hu
    have he := List.find?_some found
    have hu := List.find?_some other
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at he hu
    have same := uniqueName unique (List.mem_of_find?_eq_some found)
      (List.mem_of_find?_eq_some other) (he.1.trans hu.1.symm)
    exact Bool.false_ne_true (he.2.symm.trans (same.symm ▸ hu.2))

include ctx in
-- spec: core.check.call.part core.any.open
theorem replace_complete (h : Replace K D T c π new out) :
    replace K D O T c π new = .ok out := by
  induction h with
  | here => rfl
  | opened found _ ih => simp only [replace, found, ih]; rfl
  | part th => simp only [replace, through_complete K ctx th, ite_true]; rfl
  | any _ ih => simp only [replace, ih]; rfl

include ctx in
-- spec: core.check.call.part core.any.open
theorem replace_sound (h : replace K D O T c π new = .ok out) :
    Replace K D T c π new out := by
  induction π generalizing T c out with
  | nil =>
    change Except.ok new = (Except.ok out : Chk _) at h
    cases h
    exact .here
  | cons j π ih =>
    rw [replace.eq_def] at h
    split at h <;> simp_all only [List.cons.injEq] <;> try contradiction
    · split at h <;> try contradiction
      rw [bind_ok] at h
      obtain ⟨_, rep, eq⟩ := h
      cases eq
      exact .opened (by assumption) (ih rep)
    · rw [bind_ok] at h
      obtain ⟨_, rep, eq⟩ := h
      cases eq
      exact .any (ih rep)
    · split at h <;> try contradiction
      cases h
      exact .part (through_sound K ctx (by assumption))

variable [DecidableEq Tm] {S S' : State Tm LT} {p : RPlace Tm}

include ctx in
-- spec: core.check.call.part core.check.static core.ctx
theorem here : writesHere K D O S p c = .ok S' ↔ WritesHere K D S p c S' := by
  unfold writesHere WritesHere
  cases h : p.root with
  | stat => simp [throw, throwThe, MonadExceptOf.throw]
  | loc x =>
    cases e : S.lookup x with
    | none => simp [e, throw, throwThe, MonadExceptOf.throw]
    | some l =>
      simp only [e, bind_ok, pure, Except.pure, Except.ok.injEq]
      constructor
      · rintro ⟨_, rep, rfl⟩
        exact ⟨_, _, _, rfl, e, replace_sound K ctx rep, rfl⟩
      · rintro ⟨y, u, _, eq, lookup, rep, rfl⟩
        cases eq
        rw [e] at lookup
        cases lookup
        exact ⟨_, replace_complete K ctx rep, rfl⟩

include ctx in
-- spec: core.check.case core.check.call.part
theorem one : writes K D O S p c = .ok S' ↔ Writes K D S p c S' := by
  unfold writes Writes
  cases S.payloadUnder p with
  | none => exact here K ctx
  | some e => simp only [bind_ok, here K ctx]

include ctx in
-- spec: core.check.call.part
theorem all {ps : List (RPlace Tm × Tm)} :
    writesAll K D O S ps = .ok S' ↔ WritesAll K D S ps S' := by
  induction ps generalizing S with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons head ps ih =>
    obtain ⟨p, t⟩ := head
    rw [writesAll, bind_ok]
    constructor
    · rintro ⟨_, write, rest⟩
      exact .cons ((one K ctx).mp write) (ih.mp rest)
    · intro h
      cases h with
      | cons write rest => exact ⟨_, (one K ctx).mpr write, ih.mpr rest⟩

/- The first obstruction to a write. These labels record which diagnostic
is observed. No rule requires one diagnostic to take precedence over another. -/

-- spec: core.check.call.part core.any.open core.syntax.places core.check.move
def Blocked (T : CTy Tm LT) (c : Content Tm LT) (π : List (RProj Tm))
    (new : Content Tm LT) (code : String) : Prop :=
  match π with
  | [] => False
  | j :: rest =>
    match c, j, new with
    | .opened fs _, .field f, b =>
      match fs.lookup f with
      | none => code = "core.syntax.places"
      | some (U, a) => Blocked U a rest b code
    | .anyOpen _ _ U a, .any, b => Blocked U a rest b code
    | .whole _, k, .whole _ => ¬ Through K D T (k :: rest) ∧ code = "core.check.call.part"
    | _, _, _ => code = "core.check.move"

omit [DecidableEq Tm] in
include ctx in
-- spec: core.check.call.part core.any.open core.syntax.places core.check.move
theorem obstruction {code : String} :
    Stops CoreError.rule (replace K D O T c π new) code ↔ Blocked (D := D) K T c π new code := by
  induction π generalizing T c with
  | nil => simp [replace, Blocked, Stops, pure, Except.pure]
  | cons j π ih =>
    rw [replace.eq_def, Blocked.eq_def]
    split <;> simp_all only [List.cons.injEq] <;> try contradiction
    · split <;> simp_all only [Stops.wrap, Stops.fail, err]
    · rw [Stops.wrap, ih]
    · split
      · rename_i ok
        simp [Stops, pure, Except.pure, through_sound K ctx ok]
      · rename_i bad
        rw [Stops.fail]
        exact ⟨fun eq => ⟨fun t => bad (through_complete K ctx t), eq⟩, fun h => h.2⟩
    · rw [Stops.fail]
      split <;> first | rfl | grind

-- spec: core.check.static core.ctx core.check.call.part
def AtRoot (D : Decls Tm LT) (S : State Tm LT) (p : RPlace Tm)
    (c : Content Tm LT) (code : String) : Prop :=
  match p.root with
  | .stat _ => code = "core.check.static"
  | .loc x =>
    match S.lookup x with
    | none => code = "core.ctx"
    | some l => Blocked (D := D) K l.ty l.content p.path c code

-- spec: core.check.case core.check.call.part
def Denied (D : Decls Tm LT) (S : State Tm LT) (p : RPlace Tm)
    (c : Content Tm LT) (code : String) : Prop :=
  match S.payloadUnder p with
  | none => AtRoot K D S p c code
  | some e => AtRoot K D S e.1 (.whole e.2.2) code ∨
      ∃ S0, WritesHere K D S e.1 (.whole e.2.2) S0 ∧ AtRoot K D S0 p c code

-- spec: core.check.call.part core.check.case
inductive First (D : Decls Tm LT) : State Tm LT → List (RPlace Tm × Tm) → String → Prop where
  | here {S p t code rest} : Denied K D S p (.whole t) code → First D S ((p, t) :: rest) code
  | later {S p t S₂ rest code} : Writes K D S p (.whole t) S₂ → First D S₂ rest code →
      First D S ((p, t) :: rest) code

variable {code : String}

include ctx in
-- spec: core.check.static core.ctx core.check.call.part
theorem root_error : Stops CoreError.rule (writesHere K D O S p c) code ↔
    AtRoot K D S p c code := by
  unfold writesHere AtRoot
  cases p.root with
  | stat => rw [Stops.fail]; rfl
  | loc x =>
    cases e : S.lookup x with
    | none => simp only [e, Stops.fail, err]
    | some l => simp only [e, Stops.wrap, obstruction K ctx]

include ctx in
-- spec: core.check.case core.check.call.part
theorem one_error : Stops CoreError.rule (writes K D O S p c) code ↔
    Denied K D S p c code := by
  unfold writes Denied
  cases S.payloadUnder p with
  | none => exact root_error K ctx
  | some e => simp only [Stops.bind, root_error K ctx, here K ctx]

include ctx in
-- spec: core.check.case core.check.call.part
theorem first_error {ps : List (RPlace Tm × Tm)} :
    Stops CoreError.rule (writesAll K D O S ps) code ↔ First K D S ps code := by
  induction ps generalizing S with
  | nil =>
    constructor
    · simp [writesAll, Stops, pure, Except.pure]
    · intro h; cases h
  | cons e ps ih =>
    obtain ⟨p, t⟩ := e
    rw [writesAll, Stops.bind, one_error K ctx]
    simp only [one K ctx, ih]
    constructor
    · rintro (h | ⟨_, h, tail⟩)
      · exact .here h
      · exact .later h tail
    · intro h
      cases h with
      | here h => exact .inl h
      | later h tail => exact .inr ⟨_, h, tail⟩

-- spec: core.check.call.part core.check.case core.check.static
def stage (evidence : Context D O) (initial : State Tm LT) :
    Stage (List (RPlace Tm × Tm)) (State Tm LT) String where
  check ps := (writesAll K D O initial ps).mapError (·.rule)
  valid := WritesAll K D initial
  rejects := First K D initial
  accepts _ _ := observed_ok.trans (all K evidence)
  errors _ _ := Stops.observed.trans (first_error K evidence)

end Reference.Validity.Write
