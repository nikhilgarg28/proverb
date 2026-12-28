import Reference.Validity.ScopeTupleProgram
import Reference.Validity.PeriodTuple

/-! For a list of resolved places the elaborator can request the built-in tuple scope only for an all-Scope list. Direct emission is available even when the head contains a mix of receiver modes. A single held tuple implementing Scope takes the separate built-in route. -/
namespace Reference.Validity.ScopeTupleMode
open AliasKeys PeriodSchedule PeriodSlots

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
inductive Form where
  | builtin | direct
  deriving DecidableEq

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
def Admitted (xs : List Component) (f : Form) :=
  2 ≤ xs.length ∧ (f = .direct ∨ ∀ k ∈ xs, k = .scope)

variable (policy : Policy) (xs : List Component)

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
def schedule (f : Form) : Except Unit Plan :=
  if 2 ≤ xs.length ∧ (f = .direct ∨ xs.all (fun x => decide (x = .scope))) then
    .ok (plan policy xs)
  else .error ()

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
def Valid (f : Form) (p : Plan) := Admitted xs f ∧ PeriodSchedule.Valid policy xs p

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
theorem scheduled (f : Form) (p : Plan) : schedule policy xs f = .ok p ↔ Valid policy xs f p := by
  simp only [schedule,guard_success,Except.ok.injEq,List.all_eq_true,decide_eq_true_eq,
    planned,Valid,Admitted]

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
def stage := Stage.ofDecision (schedule policy xs) (Valid policy xs) (scheduled policy xs)

variable {policy xs}

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
theorem force (other : k ∈ xs) (ne : k ≠ .scope) :
    (stage policy xs).check .builtin = .error () := by
  rw [Stage.errors]
  rintro ⟨_,⟨_,bad|all⟩,_⟩
  · cases bad
  · exact ne (all _ other)

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
theorem mixed (v : Valid policy xs f p) (mutating : .scopeMut ∈ xs) :
    f = .direct ∧
    ∃ starts, p.before = (slots 0 xs).map Event.hold ++ starts ++ (slots 0 xs).map enter := by
  obtain ⟨⟨_,mode⟩,ok⟩ := v
  have eq := (planned ..).mpr ok
  cases eq
  exact ⟨mode.resolve_right (fun all => by cases all _ mutating),_,rfl⟩

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
theorem linear (v : Valid policy xs f p) :
    let ss := slots 0 xs
    ∃ starts ends, p.before = ss.map .hold ++ starts ++ ss.map enter ∧
      p.after = ends ++ (ss.map leave).reverse ++ (ss.map .release).reverse ∧
      Ordered ss (ss.map .hold) (ss.map enter) (ss.map leave).reverse (ss.map .release).reverse := by
  cases (planned ..).mpr v.2
  exact ⟨_,_,rfl,rfl,ordered _⟩

-- spec: gen.scope.tuple core.check.enter.tuple ops.using.head
theorem mixed_head (policy : Policy) :
    (stage policy [.scope,.scopeMut]).check .builtin = .error () ∧
    (stage policy [.scope,.scopeMut]).check .direct = .ok (plan policy [.scope,.scopeMut]) :=
  ⟨rfl,rfl⟩

end Reference.Validity.ScopeTupleMode
