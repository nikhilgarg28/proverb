import Reference.Validity.TupleDeclaration

/-! Identities below stand for already observed values. A runtime
field contributes its model to ordinary indices. Permission state
is observed through the snapshot. A mutable argument and a yielded
place have different pairs of observation times. -/
namespace Reference.Validity.TupleValues
open TupleReads SignatureRows SignatureRefs
open VersionRead (Tree refs subst)

-- spec: types.tuple.dependent types.struct.dependent types.logical.snapshot
inductive Value where
  | runtime (snapshot model : Nat)
  | logical (term : Nat)
  | permission (state model : Nat)
  | proof (term : Nat)

-- spec: types.tuple.dependent types.struct.dependent
def kind : Value → Kind
  | .runtime .. => .runtime
  | .logical _ => .logical
  | .permission .. => .permission
  | .proof _ => .proof

-- spec: types.tuple.dependent types.struct.dependent
def observed : Value → Nat
  | .runtime _ model => model
  | .permission state _ => state
  | .logical term | .proof term => term

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
structure World where
  initial : Nat → Nat
  returned : Nat → Nat
  released : Nat → Nat

-- spec: types.tuple.dependent types.struct.dependent fn.contract.final fn.accessor.final
def read (w : World) (pre : List Value) : Use → Option Nat
  | ⟨.outer n,false⟩ => some (w.initial n)
  | ⟨.outer n,true⟩ => some (w.returned n)
  | ⟨.slot i,false⟩ => pre[i]?.map observed
  | ⟨.slot i,true⟩ => some (w.released i)

-- spec: types.tuple.dependent fn.contract.final
theorem parameter (w : World) (pre : List Value) (n : Nat) :
    read w pre ⟨.outer n,false⟩ = some (w.initial n) ∧
    read w pre ⟨.outer n,true⟩ = some (w.returned n) := ⟨rfl,rfl⟩

-- spec: types.tuple.dependent fn.accessor.final
theorem place (w : World) {pre : List Value} {i : Nat} (p : pre[i]? = some v) :
    read w pre ⟨.slot i,false⟩ = some (observed v) ∧
    read w pre ⟨.slot i,true⟩ = some (w.released i) := by
  rw [read,p,read]; exact ⟨rfl,rfl⟩

-- spec: types.tuple.dependent types.struct.dependent
theorem data (w : World) {pre : List Value} {i : Nat} (p : pre[i]? = some (.runtime s m)) :
    read w pre ⟨.slot i,false⟩ = some m := (place w p).1

-- spec: types.tuple.dependent types.struct.dependent
theorem state (w : World) {pre : List Value} {i : Nat} (p : pre[i]? = some (.permission s m)) :
    read w pre ⟨.slot i,false⟩ = some s := (place w p).1

-- spec: types.tuple.dependent types.struct.dependent
abbrev Expected := Part (Option Nat)

-- spec: types.tuple.dependent types.struct.dependent fn.contract.final fn.accessor.final
def expected (w : World) (pre : List Value) (x : Field) : Expected :=
  ⟨x.mode,x.kind,subst (read w pre) x.type⟩

-- spec: types.tuple.dependent types.struct.dependent fn.closure.result
theorem ordinary (w : World) (pre : List Value) (x : Slot) :
    expected w pre (plain x) =
      SignatureValues.specialize w.initial (pre.map observed) x := by
  simp only [expected,plain,VersionRead.compose,SignatureValues.specialize,
    Part.mk.injEq,true_and,VersionRead.agree]
  intro r _
  cases r <;> simp [read,SignatureValues.read]

-- spec: types.tuple.dependent types.struct.dependent
def Prior (n : Nat) (x : Field) :=
  ∀ u ∈ refs x.type, ∀ i, u.root = .slot i → i < n

-- spec: types.tuple.dependent types.struct.dependent
theorem complete (w : World) (pre : List Value) (h : Prior pre.length x) :
    ∀ u ∈ refs x.type, ∃ v, read w pre u = some v := by
  rintro ⟨n|i,_|_⟩ m
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · have small := h _ m i rfl
    have p : pre[i]? = some pre[i] := List.getElem?_eq_getElem small
    exact ⟨_,(place w p).1⟩
  · exact ⟨_,rfl⟩

-- spec: types.tuple.dependent types.struct.dependent
theorem stable (w : World) (pre rest : List Value) (h : Prior pre.length x) :
    expected w (pre ++ rest) x = expected w pre x := by
  simp only [expected,Part.mk.injEq,true_and,VersionRead.agree]
  rintro ⟨n|i,_|_⟩ m <;> try rfl
  rw [read,read,List.getElem?_append_left (h _ m i rfl)]

-- spec: types.tuple.dependent values.open.dependent
theorem unchanged (w : World) (vs ws : List Value) (x : Field) :
    expected w vs x = expected w ws x ↔ ∀ i, Use.mk (.slot i) false ∈ refs x.type →
      vs[i]?.map observed = ws[i]?.map observed := by
  simp only [expected,Part.mk.injEq,true_and,VersionRead.agree]
  constructor
  · exact fun h i m => h _ m
  · rintro h ⟨n|i,_|_⟩ m <;> try rfl
    exact h i m

end Reference.Validity.TupleValues
