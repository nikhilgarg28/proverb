import Reference.Validity.YieldColumns

/-! A resolved name denotes a derivation of its origin. The
path below it is fixed by the operand evaluation at the site.
Origin and availability are separate obligations. -/
namespace Reference.Validity.YieldNames
open YieldBase YieldOrigin YieldColumns SepPath

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
abbrev Env := Nat → Expr

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def descend (e : Expr) (path : Path) := path.foldl Expr.part e

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem projection (path : Path) (e : Expr) (m : Loan) :
    Rooted (descend e path) m ↔ Rooted e m := by
  induction path generalizing e with
  | nil => exact Iff.rfl
  | cons step rest ih =>
    change Rooted (descend (.part e step) rest) m ↔ _
    rw [ih]
    exact ⟨by intro h; cases h; assumption,.part⟩

variable (env : Env)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def origin (p : Place) := descend (env p.root) p.path

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def Origins (v : View) :=
  v.places ≠ [] ∧ ∀ p ∈ v.places, Rooted (origin env p.2) p.1

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def ready (v : View) :=
  !v.places.isEmpty && v.places.all (fun p => valid (env p.2.root) p.1)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem admitted (v : View) : ready env v = true ↔ Origins env v := by
  simp only [ready,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,permitted,
    Origins,origin,projection]
  cases v with | mk ps _ => cases ps <;> simp

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def inspect (v : View) : Except Unit View :=
  if ready env v then .ok v else .error ()

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem inspected (v w : View) :
    inspect env v = .ok w ↔ Origins env v ∧ v = w := by
  unfold inspect
  rw [← admitted]
  split <;> simp_all

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def stage := Stage.ofDecision (inspect env) (fun v w => Origins env v ∧ v = w) (inspected env)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
def resolve (ds : Layout) := (YieldColumns.stage ds).thenDo (stage env)

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem resolved (ds : Layout) (ps : List Piece) (v : View) :
    (resolve env ds).check ps = .ok v ↔ Columns ds ps v ∧ Origins env v := by
  rw [Stage.accepts]
  change (∃ w, Columns ds ps w ∧ Origins env w ∧ w = v) ↔ _
  simp

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def core.check.accessor.pass
theorem rooted (ok : (resolve env ds).check ps = .ok v) (mem : (m,p) ∈ v.places) :
    Rooted (origin env p) m :=
  ((resolved ..).mp ok).2.2 _ mem

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def core.check.accessor.pass
theorem mutable (ok : (resolve env ds).check ps = .ok v)
    (mem : (Loan.exclusive,p) ∈ v.places) :
    ∃ r, YieldTrace.Mutable r (origin env p) ∧ base r = some .exclusive := by
  obtain ⟨r,h⟩ := YieldTrace.traced (rooted env ok mem) rfl
  exact ⟨r,h,(YieldTrace.authority h).2⟩

-- spec: fn.accessor.origin fn.accessor.one core.check.accessor-def
theorem unchanged (ok : (resolve env ds).check ps = .ok v) :
    v.values = ps.filterMap own ∧ v.places.map Prod.snd = ps.filterMap extract :=
  let h := positions ((resolved ..).mp ok).1
  ⟨h.2.2.1,h.2.1⟩

end Reference.Validity.YieldNames
