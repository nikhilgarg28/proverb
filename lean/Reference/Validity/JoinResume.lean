import Reference.Validity.JoinPiece

/-! Continuations only receive their declared names, shape and the
symbolic view of the relevant store. This interface contains no
incoming witness terms. Supply the ordinary statement judgment at
the continuation, or one each at loop body and loop exit. -/
namespace Reference.Validity.JoinResume
open JoinFrame JoinHead JoinState JoinRows JoinChecked JoinArguments VersionPath

-- spec: core.check.join core.check.loop
inductive Observation where
  | unreachable
  | unavailable
  | component (fresh : Option JoinPiece.Name)
  | available (view : JoinView.Content)
  deriving DecidableEq

-- spec: core.check.join core.check.loop
structure Interface where
  rows : List Row
  context : Context
  read : Place → Observation

-- spec: core.check.join core.check.loop
def observe (d : Decl) (rs : List Row) (p : Place) : Observation :=
  match rs.find? (fun r => decide (r.1 = p.home)) with
  | some (_,none) => .unreachable
  | some (_,some .moved) => .unavailable
  | some (_,some (.opened fs)) => .component (JoinPiece.fresh d.layout (.opened fs) p)
  | _ => .available (JoinView.observe d.frame.before d.sig.listed p)

variable {S X Y : Type}

-- spec: core.check.join core.check.loop
def view (d : Decl) (o : Output S) : Interface :=
  ⟨o.rows,o.proof.context,observe d o.rows⟩

-- spec: core.check.join core.check.loop
theorem independent (d : Decl) (a b : Output S) (states : a.rows = b.rows)
    (ctx : a.proof.context = b.proof.context) : view d a = view d b := by
  rw [view,view,states,ctx]

-- spec: core.check.join core.check.loop
theorem no_extras (check : Checker S) (site : Site) (d : Decl)
    (ok : JoinChecked.Valid check site d es r) :
    (view d r).context.parameters = d.sig.parameters ∧
      (view d r).context.fresh.map Prod.fst = d.sig.listed :=
  (signature check site d ok).symm

-- spec: core.check.join core.check.loop
def continueWith (d : Decl) (body : Stage Interface X Unit) : Stage (Output S) X Unit :=
  ⟨fun o => body.valid (view d o),fun o => body.rejects (view d o),
    fun o => body.check (view d o),fun o => body.accepts (view d o),
    fun o => body.errors (view d o)⟩

-- spec: core.check.join
def atJoin (check : Checker S) (d : Decl) (body : Stage Interface X Unit) :=
  (JoinChecked.stage check .ordinary d).thenDo (continueWith d body)

-- spec: core.check.join
theorem joined (check : Checker S) (d : Decl) (body : Stage Interface X Unit)
    (es : List (Edge S)) (x : X) :
    (atJoin check d body).check es = .ok x ↔
      ∃ o, JoinChecked.Valid check .ordinary d es o ∧ body.valid (view d o) x :=
  (atJoin check d body).accepts es x

end Reference.Validity.JoinResume
