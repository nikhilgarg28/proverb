import Reference.Validity.SignatureRows
import Reference.Validity.BarResolve

/-! The type grammar supplies the mode, classification and free
references of each input and direct result component. A nested tuple
has its own binder boundary. Keep the omitted result, single result
and tuple forms separate, including singleton and empty tuples. -/
namespace Reference.Validity.CallbackScope
open SignatureRefs SignatureRows
open BarResolve (Param Callback)
open BarSyntax (Ty Bars)

-- spec: fn.closure.type fn.closure.result
inductive Result where
  | single (type : Part Nat)
  | tuple (entries : List Row)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
structure Context where
  outer : Nat → Option Nat
  classify : Ty → Part Nat
  result : Ty → Result

-- spec: fn.closure.type fn.closure.result
inductive Shape where
  | omitted | single | tuple

-- spec: fn.closure.type fn.closure.result
def rows : Option Result → Shape × List Row
  | none => (.omitted,[])
  | some (.single t) => (.single,[⟨none,t⟩])
  | some (.tuple xs) => (.tuple,xs)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
structure Signature where
  params : List Slot
  shape : Shape
  results : List Slot

variable (c : Context)

-- spec: fn.closure.type fn.closure.generic fn.param.scope
def inputs (x : Callback) := x.params.map fun p => Row.mk p.1 (c.classify p.2)

-- spec: fn.closure.type fn.closure.result
def output (x : Callback) := rows (x.result.map c.result)

-- spec: fn.closure.type fn.closure.result fn.param.scope
def body (x : Callback) := after (start c.outer) 0 (inputs c x)

-- spec: fn.closure.type fn.closure.generic fn.closure.result fn.param.scope
def Valid (x : Callback) (y : Signature) :=
  Binds (start c.outer) 0 (inputs c x) y.params ∧ y.shape = (output c x).1 ∧
    Binds (body c x) x.params.length (output c x).2 y.results

-- spec: fn.closure.type fn.closure.generic fn.closure.result fn.param.scope
def check (x : Callback) : Except Unit Signature := do
  let ps ← bindRows (start c.outer) 0 (inputs c x)
  let rs ← bindRows (body c x) x.params.length (output c x).2
  return ⟨ps,(output c x).1,rs⟩

-- spec: fn.closure.type fn.closure.generic fn.closure.result fn.param.scope
theorem checked (x : Callback) (y : Signature) : check c x = .ok y ↔ Valid c x y := by
  rcases y with ⟨ps,k,rs⟩
  simp only [check,bind_ok,bound,pure,Except.pure,Except.ok.injEq,Signature.mk.injEq,Valid]
  constructor
  · rintro ⟨_,p,_,q,rfl,rfl,rfl⟩; exact ⟨p,rfl,q⟩
  · rintro ⟨p,rfl,q⟩; exact ⟨_,p,_,q,rfl,rfl,rfl⟩

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def stage := Stage.ofDecision (check c) (Valid c) (checked c)

-- spec: fn.closure.type fn.closure.generic fn.closure.result syntax.any.type
def pipeline := BarResolve.pipeline.thenDo (stage c)

-- spec: fn.closure.type fn.closure.generic fn.closure.result syntax.any.type
theorem source (x : Bars) (y : Signature) :
    (pipeline c).check x = .ok y ↔
      ∃ a, (∃ h, BarSyntax.Valid x h ∧ BarResolve.Declares h a) ∧ Valid c a y := Stage.accepts ..

variable {c : Context}

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem sizes (h : Valid c x y) :
    y.params.length = x.params.length ∧ y.results.length = (output c x).2.length := by
  exact ⟨(arity h.1).symm.trans (List.length_map ..),(arity h.2.2).symm⟩

-- spec: fn.closure.type fn.closure.generic fn.param.scope
theorem parameter (h : Valid c x y) {i : Nat} (atI : x.params[i]? = some p) :
    ∃ t, y.params[i]? = some ⟨(c.classify p.2).mode,(c.classify p.2).kind,t⟩ ∧
      Resolves (after (start c.outer) 0 ((inputs c x).take i)) (c.classify p.2).type t :=
  position h.1 (show (inputs c x)[i]? = some ⟨p.1,c.classify p.2⟩ by
    rw [inputs,List.getElem?_map,atI]; rfl)

-- spec: fn.closure.type fn.closure.result
theorem component (h : Valid c x y) {i : Nat} (atI : (output c x).2[i]? = some r) :
    ∃ t, y.results[i]? = some ⟨r.part.mode,r.part.kind,t⟩ ∧
      Resolves (after (body c x) x.params.length ((output c x).2.take i)) r.part.type t :=
  position h.2.2 atI

-- spec: fn.closure.result fn.param.scope
theorem visible (c : Context) (x : Callback) :
    Earlier x.params.length (body c x) := by
  have a := earlier (fresh c.outer) (inputs c x)
  rw [Nat.zero_add,show (inputs c x).length = x.params.length from List.length_map ..] at a
  exact a

-- spec: fn.closure.result fn.closure.generic
theorem previous (h : Valid c x y) {i : Nat} (atI : y.results[i]? = some r)
    (m : Root.slot j ∈ VersionRead.refs r.type) :
    j < y.params.length ∨ ∃ k, k < i ∧ j = y.params.length+k := by
  rw [(sizes h).1]
  have lt := before h.2.2 (visible c x) atI m
  by_cases p : j < x.params.length
  · exact .inl p
  · exact .inr ⟨j-x.params.length,by omega,by omega⟩

end Reference.Validity.CallbackScope
