import Reference.Validity.Parameter
import Reference.Validity.Projection
import Reference.Validity.Access
import Reference.Validity.Write

/-! Copy and move operands. Resolution may fail before the access test.
For a move the write-back has its own obligations and outcome. -/
namespace Reference.Validity.Read
open Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm] [DecidableEq LT]
    (K : Logic Tm LT) {D : Decls Tm LT} {O : Oracle Tm LT}

-- spec: core.check.copy core.check.move
structure Context (D : Decls Tm LT) (O : Oracle Tm LT) : Prop extends Write.Context D O where
  copy : ∀ T, O.copy T = true ↔ D.copy T

open Kernel in
-- spec: core.check.copy core.check.move
theorem kernelContext (P : Program) (unique : (P.enums.map EnumDecl.name).Nodup) :
    Context (decls P) (oracle P) where
  toContext := Write.kernelContext P unique
  copy _ := Iff.rfl

abbrev Found (Tm LT : Type) := (RPlace Tm × CTy Tm LT × Content Tm LT) × Gen Tm LT
abbrev Result (Tm LT : Type) := (CTy Tm LT × Tm × State Tm LT) × Gen Tm LT

/- Factor the monadic operations to expose their observable results.
The independent success judgment throughout is OperandOk. -/
-- spec: core.check.copy core.ctx.unsized core.check.hold
def copyResult (O : Oracle Tm LT) (S : State Tm LT) :
    Found Tm LT → Except String (Result Tm LT)
  | ((rp, T, .whole t), g) =>
    if !O.copy T then .error "core.check.copy"
    else if T.unsized then .error "core.ctx.unsized"
    else if !canRead K S rp then .error "core.check.hold"
    else .ok ((T, t, S), g)
  | _ => .error "core.check.copy"

-- spec: core.check.move core.ctx.unsized core.check.hold core.check.put
def moveResult (D : Decls Tm LT) (O : Oracle Tm LT) (S : State Tm LT) :
    Found Tm LT → Except String (Result Tm LT)
  | ((rp, T, .whole t), g) =>
    if O.copy T then .error "core.check.move"
    else if T.unsized then .error "core.ctx.unsized"
    else if T.isLogical then .error "core.check.put"
    else if !canWrite K S rp then .error "core.check.hold"
    else (fun S' => ((T, t, S'), g)) <$> (writes K D O S rp .moved).mapError (·.rule)
  | _ => .error "core.check.move"

variable (S : State Tm LT) (g : Gen Tm LT) (p : Place Tm LT)

-- spec: core.check.copy core.ctx.unsized core.check.hold
theorem copy_run : Operands.one K D O S g (.copy p) =
    (((place K D O S p).run g).mapError (·.rule) >>= copyResult K O S) := by
  unfold Operands.one
  rw [operand, StateT.run_bind]
  cases (place K D O S p).run g with
  | error => rfl
  | ok v =>
    rcases v with ⟨⟨rp, T, c⟩, g'⟩
    cases c <;> try rfl
    simp only [Bind.bind, Except.bind, Except.mapError, copyResult, need, StateT.bind, StateT.run]
    cases O.copy T <;> cases T.unsized <;> cases canRead K S rp <;> rfl

-- spec: core.check.move core.ctx.unsized core.check.hold core.check.put
theorem move_run : Operands.one K D O S g (.move p) =
    (((place K D O S p).run g).mapError (·.rule) >>= moveResult K D O S) := by
  unfold Operands.one
  rw [operand, StateT.run_bind]
  cases (place K D O S p).run g with
  | error => rfl
  | ok v =>
    rcases v with ⟨⟨rp, T, c⟩, g'⟩
    cases c <;> try rfl
    simp only [Bind.bind, Except.bind, Except.mapError, moveResult, need, StateT.bind, StateT.run]
    cases O.copy T <;> cases T.unsized <;> cases T.isLogical <;>
      cases canWrite K S rp <;> try rfl
    cases writes K D O S rp .moved <;> rfl

variable {p : Place Tm LT} (ctx : Context D O)
    {missing : State Tm LT → String → Prop} (resolve : Places.Resolves K D O p missing)
    {rp : RPlace Tm} {T : CTy Tm LT} {c : Content Tm LT} {g' : Gen Tm LT}

omit [DecidableEq LT] in
include ctx in
-- spec: core.check.copy core.ctx.unsized core.check.hold
theorem copy_ok {out : Result Tm LT} :
    copyResult K O S ((rp, T, c), g) = .ok out ↔
      ∃ t, c = .whole t ∧ D.copy T ∧ T.unsized = false ∧ S.canRead K rp ∧
        ((T, t, S), g) = out := by
  cases c <;> simp only [copyResult] <;> try simp
  simp [← ctx.copy, ← Access.read]
  split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all

omit [DecidableEq LT] in
include ctx in
-- spec: core.check.move core.ctx.unsized core.check.hold core.check.put
theorem move_ok {out : Result Tm LT} :
    moveResult K D O S ((rp, T, c), g) = .ok out ↔
      ∃ t S', c = .whole t ∧ ¬ D.copy T ∧ T.unsized = false ∧ T.isLogical = false ∧
        S.canWrite K rp ∧ Writes K D S rp .moved S' ∧ ((T, t, S'), g) = out := by
  cases c <;> simp only [moveResult] <;> try simp
  simp only [← ctx.copy, ← Access.write]
  split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all
  rw [map_ok]
  simp only [observed_ok, Write.one K ctx.toContext]

include ctx resolve in
-- spec: core.check.copy core.syntax.places
theorem copy_accepts (U t S' g') :
    Operands.one K D O S g (.copy p) = .ok ((U,t,S'),g') ↔
      OperandOk K D S (.copy p) U t S' ∧ g' = g := by
  rw [copy_run, bind_ok]
  have placeOk := (resolve S g).1
  constructor
  · rintro ⟨⟨⟨rp,T,c⟩,g₁⟩, ok, cont⟩
    obtain ⟨found, rfl⟩ := (placeOk ..).mp (observed_ok.mp ok)
    obtain ⟨_, rfl, copy, sized, allowed, eq⟩ := (copy_ok K S _ ctx).mp cont
    cases eq
    exact ⟨.copy found copy sized allowed, rfl⟩
  · rintro ⟨ok, rfl⟩
    cases ok with
    | copy found copy sized allowed =>
      exact ⟨_, observed_ok.mpr ((placeOk ..).mpr ⟨found, rfl⟩),
        (copy_ok K S _ ctx).mpr ⟨_, rfl, copy, sized, allowed, rfl⟩⟩

include ctx resolve in
-- spec: core.check.move core.syntax.places
theorem move_accepts (U t S' g') :
    Operands.one K D O S g (.move p) = .ok ((U,t,S'),g') ↔
      OperandOk K D S (.move p) U t S' ∧ g' = g := by
  rw [move_run, bind_ok]
  have placeOk := (resolve S g).1
  constructor
  · rintro ⟨⟨⟨rp,T,c⟩,g₁⟩, ok, cont⟩
    obtain ⟨found, rfl⟩ := (placeOk ..).mp (observed_ok.mp ok)
    obtain ⟨_, _, rfl, own, sized, data, access, written, eq⟩ := (move_ok K S _ ctx).mp cont
    cases eq
    exact ⟨.move found own sized data access written, rfl⟩
  · rintro ⟨ok, rfl⟩
    cases ok with
    | move found own sized data access written =>
      exact ⟨_, observed_ok.mpr ((placeOk ..).mpr ⟨found, rfl⟩),
        (move_ok K S _ ctx).mpr ⟨_, _, rfl, own, sized, data, access, written, rfl⟩⟩

/-- A diagnostic is observed only after any preceding obligations hold.
The order reflects the implementation. The acceptance judgments above
do not require a particular order. -/
-- spec: core.check.copy core.ctx.unsized core.check.hold
def CopyDenied (D : Decls Tm LT) (S : State Tm LT) (rp : RPlace Tm)
    (T : CTy Tm LT) (c : Content Tm LT) (code : String) : Prop :=
  match c with
  | .whole _ =>
    (¬ D.copy T ∧ code = "core.check.copy") ∨ D.copy T ∧
    ((T.unsized = true ∧ code = "core.ctx.unsized") ∨
     (T.unsized = false ∧ ¬ S.canRead K rp ∧ code = "core.check.hold"))
  | _ => code = "core.check.copy"

-- spec: core.check.move core.ctx.unsized core.check.hold core.check.put
def MoveDenied (D : Decls Tm LT) (S : State Tm LT) (rp : RPlace Tm)
    (T : CTy Tm LT) (c : Content Tm LT) (code : String) : Prop :=
  match c with
  | .whole _ =>
    (D.copy T ∧ code = "core.check.move") ∨ ¬ D.copy T ∧
    ((T.unsized = true ∧ code = "core.ctx.unsized") ∨ T.unsized = false ∧
     ((T.isLogical = true ∧ code = "core.check.put") ∨ T.isLogical = false ∧
      ((¬ S.canWrite K rp ∧ code = "core.check.hold") ∨
       (S.canWrite K rp ∧ Write.Denied K D S rp .moved code))))
  | _ => code = "core.check.move"

variable {code : String}
omit [DecidableEq LT] in
include ctx in
-- spec: core.check.copy core.ctx.unsized core.check.hold
theorem copy_fault : copyResult K O S ((rp, T, c), g) = .error code ↔
    CopyDenied K D S rp T c code := by
  cases c <;> simp only [copyResult, CopyDenied, Except.error.injEq] <;> try exact eq_comm
  simp only [← ctx.copy, ← Access.read]
  cases O.copy T <;> cases T.unsized <;> cases canRead K S rp <;> simp [eq_comm]

omit [DecidableEq LT] in
include ctx in
-- spec: core.check.move core.ctx.unsized core.check.hold core.check.put
theorem move_fault : moveResult K D O S ((rp, T, c), g) = .error code ↔
    MoveDenied K D S rp T c code := by
  cases c <;> simp only [moveResult, MoveDenied, Except.error.injEq] <;> try exact eq_comm
  simp only [← ctx.copy, ← Access.write]
  cases O.copy T <;> cases T.unsized <;> cases T.isLogical <;>
    cases canWrite K S rp <;> simp [eq_comm]
  rw [← Write.one_error K ctx.toContext]
  cases writes K D O S rp .moved <;> simp [Stops, Except.mapError, Functor.map, Except.map, eq_comm]

-- spec: core.syntax.places core.check.copy core.check.move types.param.const.value
def Refused (D : Decls Tm LT) (S : State Tm LT) : Operand Tm LT → String → Prop
  | .copy p, code => Projection.Failure K D p S code ∨
      ∃ rp T c, PlaceOk K D S p rp T c ∧ CopyDenied K D S rp T c code
  | .move p, code => Projection.Failure K D p S code ∨
      ∃ rp T c, PlaceOk K D S p rp T c ∧ MoveDenied K D S rp T c code
  | .param n, code => ¬ Parameter.Typed K D S n ∧ code = "core.check.const"
  | o, code => Operands.LiteralError S o code

variable (resolved : Places.Resolves K D O p (Projection.Failure K D p))

include ctx resolved in
-- spec: core.check.copy core.syntax.places
theorem copy_errors (why : String) :
    Operands.one K D O S g (.copy p) = .error why ↔ Refused K D S (.copy p) why := by
  rw [copy_run, Operands.bind_error, Stops.observed, (resolved S g).2, Refused]
  apply or_congr_right
  constructor
  · rintro ⟨⟨⟨rp, T, c⟩, g₁⟩, ok, fail⟩
    obtain ⟨found, rfl⟩ := ((resolved S g).1 ..).mp (observed_ok.mp ok)
    exact ⟨_, _, _, found, (copy_fault K S _ ctx).mp fail⟩
  · rintro ⟨_, _, _, found, denied⟩
    exact ⟨_, observed_ok.mpr (((resolved S g).1 ..).mpr ⟨found, rfl⟩),
      (copy_fault K S _ ctx).mpr denied⟩

include ctx resolved in
-- spec: core.check.move core.syntax.places
theorem move_errors (why : String) :
    Operands.one K D O S g (.move p) = .error why ↔ Refused K D S (.move p) why := by
  rw [move_run, Operands.bind_error, Stops.observed, (resolved S g).2, Refused]
  apply or_congr_right
  constructor
  · rintro ⟨⟨⟨rp, T, c⟩, g₁⟩, ok, fail⟩
    obtain ⟨found, rfl⟩ := ((resolved S g).1 ..).mp (observed_ok.mp ok)
    exact ⟨_, _, _, found, (move_fault K S _ ctx).mp fail⟩
  · rintro ⟨_, _, _, found, denied⟩
    exact ⟨_, observed_ok.mpr (((resolved S g).1 ..).mpr ⟨found, rfl⟩),
      (move_fault K S _ ctx).mpr denied⟩

-- spec: core.syntax.places core.check.literal core.check.copy core.check.move types.param.const.value
def Domain (word : Nat) : Operand Tm LT → Prop
  | .const c => Constant.Resolved word c
  | .param _ => True
  | .copy p | .move p => Projection.Path p
  | _ => False

include ctx in
-- spec: core.syntax.places core.check.copy core.check.move core.check.literal types.param.const.value
theorem single (parameters : Parameter.Agreement K D O) {o : Operand Tm LT} (h : Domain D.usize o) :
    Operands.Local K D O (Refused K D) o := by
  intro S g
  cases o with
  | const c =>
    exact ⟨Constant.agrees K D O S g ⟨c,h⟩, Constant.errors K D O S g ⟨c,h⟩⟩
  | param n => exact ⟨Parameter.accepts K D O S g n parameters, Parameter.errors K D O S g n parameters⟩
  | copy p =>
    have name := Projection.resolves K D O ctx.toContext h
    exact ⟨copy_accepts K S g ctx name, copy_errors K S g ctx name⟩
  | move p =>
    have name := Projection.resolves K D O ctx.toContext h
    exact ⟨move_accepts K S g ctx name, move_errors K S g ctx name⟩
  | _ => contradiction

-- spec: core.syntax.statements core.syntax.places core.check.copy core.check.move core.check.literal types.param.const.value
def stage (evidence : Context D O) (parameters : Parameter.Agreement K D O) :
    Stage {os : List (Operand Tm LT) // ∀ o ∈ os, Domain D.usize o}
      ((List (CTy Tm LT) × List Tm × State Tm LT) × Gen Tm LT) String where
  check xs := Operands.many K D O S g xs.val
  valid xs out := OperandsOk K D S xs.val out.1.1 out.1.2.1 out.1.2.2 ∧ out.2 = g
  rejects xs := Operands.First K D (Refused K D) S xs.val
  accepts xs _ := Operands.accepts K D O (Refused K D) S g
    (fun o h => single K evidence parameters (xs.property o h)) _ _ _ _
  errors xs := Operands.errors K D O (Refused K D) S g
    (fun o h => single K evidence parameters (xs.property o h))

omit [DecidableEq Tm] [DecidableEq LT] in
-- spec: core.ctx.unsized
theorem unsized (U : CTy Tm LT) :
    U.unsized = true ↔ U = .str ∨ ∃ A, U = .slice A := by
  cases U <;> simp [CTy.unsized]

omit [DecidableEq Tm] [DecidableEq LT] in
-- spec: core.check.put core.any.held
theorem logical (U : CTy Tm LT) :
    U.isLogical = true ↔ (∃ A f, U = .logical A f) ∨
      ∃ bs ls A f, U = .any bs ls (.logical A f) := by
  cases U <;> try simp [CTy.isLogical]
  rename_i body
  cases body <;> simp

/-- The static rule forbids moving even an existing, whole, sized static.
The executable checker reports the earliest failed operand requirement. -/
-- spec: core.check.static core.check.move
theorem static_move (x : String) :
    Operands.one K D O S g (.move (.stat x)) = .error
      (match D.statics x with
       | none => "core.check.static"
       | some (T, _) =>
         if O.copy T then "core.check.move"
         else if T.unsized then "core.ctx.unsized"
         else if T.isLogical then "core.check.put"
         else "core.check.hold") := by
  rw [move_run, place]
  cases D.statics x with
  | none => rfl
  | some entry =>
    obtain ⟨T, t⟩ := entry
    change moveResult K D O S ((⟨.stat x, []⟩, T, .whole t), g) = _
    simp only [moveResult, canWrite, exclusive, Bool.and_false]
    cases O.copy T <;> cases T.unsized <;> cases T.isLogical <;> rfl

end Reference.Validity.Read
