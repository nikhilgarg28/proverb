import Reference.Validity.Traversal

/-! The comparison declarations of RFC 0064. This is a fixed projection
of std. Container keys refer to the runtime impls. Model relations for
non-tuple carriers are looked up at the carrier, e.g. Seq. -/
namespace Reference.Validity.TupleCatalog

-- spec: gen.std.tuple-impl
inductive Runtime where
  | partialEq | eq | partialOrd | ord
  deriving DecidableEq

-- spec: gen.std.tuple-impl
inductive Relation where
  | partialEquiv | equiv | partialOrder | totalOrder
  deriving DecidableEq

-- spec: gen.std.tuple-impl
inductive Container where
  | array | slice | option | result
  deriving DecidableEq

-- spec: gen.std.tuple-impl
inductive Key where
  | tuple (arity : Nat) (method : Runtime)
  | model (arity : Nat) (relation : Relation)
  | aggregate (shape : Container) (method : Runtime)
  deriving DecidableEq

-- spec: gen.std.tuple-impl
abbrev Key.components : Key → Nat
  | .tuple n _ | .model n _ => n
  | .aggregate .result _ => 2
  | .aggregate _ _ => 1

-- spec: gen.std.tuple-impl
def methods : List Runtime := [.partialEq,.eq,.partialOrd,.ord]

-- spec: gen.std.tuple-impl
def relations : List Relation := [.partialEquiv,.equiv,.partialOrder,.totalOrder]

-- spec: gen.std.tuple-impl
def containers : List Container := [.array,.slice,.option,.result]

-- spec: gen.std.tuple-impl
def arities : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]

-- spec: gen.std.tuple-impl
def catalog : List Key :=
  arities.flatMap (fun n => methods.map (.tuple n) ++ relations.map (.model n)) ++
    containers.flatMap (fun s => methods.map (.aggregate s))

-- spec: gen.std.tuple-impl
def Listed : Key → Prop
  | .tuple n _ | .model n _ => n ≤ 12
  | .aggregate _ _ => True

-- spec: gen.std.tuple-impl
theorem arity (n : Nat) : n ∈ arities ↔ n ≤ 12 := by
  have same : arities = List.range 13 := by decide
  rw [same,List.mem_range]
  exact Nat.lt_succ_iff

-- spec: gen.std.tuple-impl
theorem listed (key : Key) : key ∈ catalog ↔ Listed key := by
  have allR (r : Runtime) : r ∈ methods := by cases r <;> decide
  have allL (r : Relation) : r ∈ relations := by cases r <;> decide
  have allC (s : Container) : s ∈ containers := by cases s <;> decide
  cases key <;> simp [catalog,List.mem_flatMap,Listed,arity,allR,allL,allC]

-- spec: gen.std.tuple-impl
theorem distinct : catalog.Nodup := by
  set_option maxRecDepth 10000 in
    decide

end Reference.Validity.TupleCatalog
