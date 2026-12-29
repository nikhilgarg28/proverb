import Reference.Validity.ScopeTupleResults

/-! One component of the built-in expansion. Ordinary binding assigns a distinct receiver name to each projection of the held place. Name contexts at entry include the binders of earlier components. The two scalar stages check every actual call and the permission used by the exit. -/
namespace Reference.Validity.ScopeTupleCall
open ScopeTupleTree ScopeTupleResults EntryMethod

-- spec: gen.scope.tuple core.check.enter.tuple
structure Context where
  env : Env
  scope : ScopeTupleDerive.Table
  root : SepPath.Place
  name : List Nat → Nat
  distinct : ∀ i j, name i = name j → i = j
  atEntry : List Nat → EntryOpen.Context

-- spec: gen.scope.tuple core.check.enter.tuple
structure Cell where
  type : Nat
  input : EntryOpen.Input
  stop : EntryClose.Call

-- spec: gen.scope.tuple core.check.enter.tuple
def part (x : Cell) : Part :=
  let p := x.input.pin
  ⟨p.instanceId,p.key,p.self.name,x.input.result⟩

-- spec: gen.scope.tuple core.check.enter.tuple
abbrev Slot := List Nat × Cell

-- spec: gen.scope.tuple core.check.enter.tuple
def chosen (x : Cell) : ScopeTupleDerive.Instance := ⟨x.input.pin.instanceId,x.input.pin.decl⟩

variable (ctx : Context)

-- spec: gen.scope.tuple core.check.enter.tuple
def receiver (s : Slot) : Receiver := ⟨ctx.name s.1,s.2.type,.shared⟩

-- spec: gen.scope.tuple core.check.enter.tuple
def place (s : Slot) := ScopeTupleLocate.place ctx.root s.1

-- spec: gen.scope.tuple core.check.enter.tuple
def Opens (s : Slot) :=
  ScopeTupleDerive.Supplies ctx.scope s.2.type (chosen s.2) ∧
  ∃ o, EntryOpen.Valid ctx.env (receiver ctx s) (ctx.atEntry s.1) s.2.input o

-- spec: gen.scope.tuple core.check.enter.tuple
def beginCall (s : Slot) : Except Unit Unit := do
  let d := chosen s.2
  if ctx.scope s.2.type = some d ∧ d.decl.type = s.2.type ∧ d.decl.kind = .scope then
    let _ ← EntryOpen.check ctx.env (receiver ctx s) (ctx.atEntry s.1) s.2.input
    return ()
  else .error ()

-- spec: gen.scope.tuple core.check.enter.tuple
theorem opened (s : Slot) (v : Unit) : beginCall ctx s = .ok v ↔ Opens ctx s := by
  cases v
  simp only [beginCall,guard_success,bind_ok,EntryOpen.checked,pure,Except.pure,and_true,
    Opens,ScopeTupleDerive.Supplies]

-- spec: gen.scope.tuple core.check.enter.tuple
def opening := Stage.ofDecision (beginCall ctx) (fun s _ => Opens ctx s) (opened ctx)

-- spec: gen.scope.tuple core.check.enter.tuple
def Closes (s : Slot) :=
  ∃ rest, EntryClose.Valid ctx.env s.2.input.pin s.2.stop rest

-- spec: gen.scope.tuple core.check.enter.tuple
def endCall (s : Slot) : Except Unit Unit := do
  let _ ← EntryClose.check ctx.env s.2.input.pin s.2.stop
  return ()

-- spec: gen.scope.tuple core.check.enter.tuple
theorem closed (s : Slot) (v : Unit) : endCall ctx s = .ok v ↔ Closes ctx s := by
  cases v
  simp only [endCall,bind_ok,EntryClose.checked,pure,Except.pure,and_true,Closes]

-- spec: gen.scope.tuple core.check.enter.tuple
def closing := Stage.ofDecision (endCall ctx) (fun s _ => Closes ctx s) (closed ctx)

variable {ctx}

-- spec: gen.scope.tuple core.check.enter.tuple
theorem emits (ok : Opens ctx s) :
    let x := s.2
    let p := part x
    x.input.pin.self = receiver ctx s ∧ x.input.pin.key.type = x.input.pin.decl.ownKey ∧
    (EntryOpen.bind ctx.env x.input).value = (p.value,inside ctx.env p) ∧
    ((EntryOpen.bind ctx.env x.input).facts.map Prod.snd) =
      [.key p.key,.permission (held ctx.env p),fact p] := by
  obtain ⟨decl,o,h⟩ := ok
  have kind : s.2.input.pin.decl.kind = .scope := decl.2.2
  have eq := h.2.2.2.2.2
  have facts := (EntryOpen.all_bound _ _ _ h).2.1
  rw [eq] at facts
  refine ⟨h.1.2.1,?_,rfl,?_⟩
  · simpa [keyType,kind] using h.1.2.2.2.2.2.1
  · rw [facts]
    simp [EntryOpen.returned,given,due,kind,PeriodContract.members,PeriodContract.ordinary,
      part,held,fact]

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem paid (v : Opens ctx s) (c : Closes ctx s) :
    let p := s.2.input.pin
    s.2.stop.key = p.key ∧ s.2.stop.extras = p.args ∧
    ∃ rest, EntryValue.Pass (held ctx.env (part s.2))
      (ctx.env.copyable (held ctx.env (part s.2))) s.2.stop.payment rest := by
  obtain ⟨r,h⟩ := c
  have kind : s.2.input.pin.decl.kind = .scope := v.1.2.2
  refine ⟨h.1.2.2.1,h.1.2.2.2,r,?_⟩
  simpa [due,given,kind,PeriodContract.members,PeriodContract.ordinary,part,held] using h.2.2

-- spec: gen.scope.tuple core.check.enter.tuple core.check.enter.pinned
theorem trace (v : Opens ctx s) (c : Closes ctx s) :
    EntryTrace.Path ctx.env (receiver ctx s) .fresh
      [.enter (ctx.atEntry s.1) s.2.input,.leave s.2.stop,.release] .released := by
  obtain ⟨_,o,h⟩ := v
  obtain ⟨r,pay⟩ := c
  have same : o.pin = s.2.input.pin := by rw [h.2.2.2.2.2]; rfl
  rw [← same] at pay
  exact .cons (.enter h) (.cons (.leave pay) (.cons .release .nil))

end Reference.Validity.ScopeTupleCall
