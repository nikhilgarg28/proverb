import Reference.Validity.RootWait

/-! Mutex waits after establishing the lock links. A strict order is derived from forward reachability and absence of reverse reachability. A retained guard admits an edge without that order. The conclusion concerns cycles of these lock waits only. -/
namespace Reference.Validity.RootOrder
open RootKind RootWait

variable {T : Type} (link : T → T → Prop)

-- spec: perm.root.deadlock
inductive Leads : T → T → Prop where
  | edge : link a b → Leads a b
  | chain : Leads a b → Leads b c → Leads a c

-- spec: perm.root.deadlock
def Before (a b : T) := Leads link a b ∧ ¬ Leads link b a

-- spec: perm.root.deadlock
theorem transitive (ab : Before link a b) (bc : Before link b c) :
    Before link a c :=
  ⟨.chain ab.1 bc.1,fun ca => ab.2 (.chain bc.1 ca)⟩

-- spec: perm.root.deadlock
theorem strict (a : T) : ¬ Before link a a := fun h => h.2 h.1

variable (b : List Kind)

-- spec: perm.root.deadlock
inductive Edge (x y : T) : Prop where
  | inner (p : Bool) : (p = true ↔ Before link x y) →
      stage.check ⟨.lockIn p,b⟩ = .ok .ordered → Edge x y
  | held (t : Bool) : stage.check ⟨.acquire t,b⟩ = .ok (.guard t) → Edge x y

-- spec: perm.root.deadlock
theorem criterion (x y : T) :
    Edge link b x y ↔ Before link x y ∨ Kind.deadlock ∈ b := by
  constructor
  · intro e
    cases e with
    | inner p cert ok =>
      cases p with
      | false => cases ok
      | true => exact .inl (cert.mp rfl)
    | held t ok => exact .inr ((hands b t).mp ok)
  · rintro (ord|dead)
    · exact .inner true (iff_of_true rfl ord) (order b)
    · exact .held true ((hands b true).mpr dead)

-- spec: perm.root.deadlock
theorem acyclic (absent : Kind.deadlock ∉ b)
    (path : Leads (Edge link b) x y) : Before link x y := by
  induction path with
  | edge e => exact ((criterion link b _ _).mp e).resolve_right absent
  | chain _ _ ih jh => exact transitive link ih jh

-- spec: perm.root.deadlock
theorem no_cycle (absent : Kind.deadlock ∉ b) (x : T) :
    ¬ Leads (Edge link b) x x := fun h => strict link x (acyclic link b absent h)

-- spec: perm.root.deadlock
theorem reverse (held : Kind.deadlock ∈ b) (x y : T) :
    Leads (Edge link b) x x :=
  .chain (.edge ((criterion link b x y).mpr (.inr held)))
    (.edge ((criterion link b y x).mpr (.inr held)))

end Reference.Validity.RootOrder
