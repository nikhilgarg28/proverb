import Reference.Validity.ScopeTupleDebit

/-! The names of generated component results are fresh across the entire tuple. The body may move or replace any of its Held permissions. Check every exit against the actual store after that body, with the effects of earlier exits taken into account. -/
namespace Reference.Validity.ScopeTupleOwned
open ScopeTupleProgram ScopeTupleCall ScopeTupleDebit ScopeTupleTree EntryValue

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def bindings (t : Tree Cell) : List Nat :=
  (leaves t).flatMap fun x => x.input.result :: x.input.names

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def operands (o : Output) : List Operand := o.calls.after.map fun call => call.2.payment

variable (ctx : Context) (post : Store)

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def Valid (ts : List (Tree Cell)) (o : Output × Store) :=
  (bindings (.tuple ts)).Nodup ∧ ScopeTupleProgram.Valid ctx (.tuple ts) o.1 ∧
    Pays post (operands o.1) o.2

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def check (ts : List (Tree Cell)) : Except Unit (Output × Store) :=
  if (bindings (.tuple ts)).Nodup then do
    let o ← compile ctx ts
    let after ← pay post (operands o)
    return (o,after)
  else .error ()

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem checked (ts : List (Tree Cell)) (o : Output × Store) :
    check ctx post ts = .ok o ↔ Valid ctx post ts o := by
  simp only [check,guard_success,bind_ok,compiled,ScopeTupleDebit.paid,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨a,b,v,q,h,rfl⟩; exact ⟨a,v,h⟩
  · exact fun h => ⟨h.1,_,h.2.1,_,h.2.2,rfl⟩

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
def stage := Stage.ofDecision (check ctx post) (Valid ctx post) (checked ctx post)

variable {ctx post}

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem ordered (ok : Valid ctx post ts o) :
    operands o.1 = (leaves (.tuple ts)).reverse.map (fun x => x.stop.payment) := by
  have eq := (ScopeTupleExpand.canonical _ ok.2.1.2.1).2
  rw [operands,← eq,ScopeTupleExpand.emit,← ScopeTupleLocate.order,← List.map_reverse]
  rw [List.map_map,List.map_map]; rfl

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem present (ok : Valid ctx post ts o) (pos : At (.tuple ts) ns x) :
    x.stop.payment ∈ operands o.1 := by
  rw [ordered ok,← ScopeTupleLocate.order]
  exact List.mem_map.mpr ⟨x,List.mem_reverse.mpr (List.mem_map.mpr
    ⟨(ns,x),(ScopeTupleLocate.located ..).mpr pos,rfl⟩),rfl⟩

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem consumes (ok : Valid ctx post ts o) (pos : At (.tuple ts) ns x) :
    let ty := ctx.env.held (part x).id (part x).key
    ∃ n, post n = some ty ∧ x.stop.payment.value = some ⟨ty,n⟩ ∧
      ((x.stop.payment.mode = .move ∧ o.2 n = none) ∨
       (x.stop.payment.mode = .copy ∧ ctx.env.copyable ty = true)) := by
  obtain ⟨_,_,_,pass⟩ := ScopeTupleProgram.exit ok.2.1 pos
  obtain ⟨n,v,mode⟩ := ordinary pass
  have m := present ok pos
  change Operand.mk x.stop.payment.value x.stop.payment.mode ∈ _ at m
  rw [v] at m
  refine ⟨n,once ok.2.2 m,v,?_⟩
  rcases mode with ⟨mv,_⟩|⟨cp,c,_⟩
  · rw [mv] at m; exact .inl ⟨mv,exhausted ok.2.2 m⟩
  · exact .inr ⟨cp,c⟩

-- spec: gen.scope.tuple core.check.enter.tuple perm.tuple
theorem missing (pos : At (.tuple ts) ns x)
    (value : x.stop.payment.value = some ⟨ty,n⟩) (lost : post n = none) :
    (stage ctx post).check ts = .error () := by
  rw [Stage.errors]
  rintro ⟨o,h⟩
  have m := present h pos
  change Operand.mk x.stop.payment.value x.stop.payment.mode ∈ _ at m
  rw [value] at m
  have eq := once h.2.2 m
  rw [lost] at eq; cases eq

end Reference.Validity.ScopeTupleOwned
