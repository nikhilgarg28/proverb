import Reference.Validity.WrittenExit

/-! Entry is after the head of a for. The iterator step, like a while
test, executes on every visit, including the first. The natural exit
passes through the else block and the break exit does not. -/
namespace Reference.Validity.WrittenLoop
open WrittenRoute WrittenRepeat WrittenBlock WrittenVisits WrittenExit JoinFactFresh

-- spec: elab.loop.writes
inductive Form where
  | plain
  | whileDo (test otherwise : Block)
  | forIn (head takeNext otherwise : Block)

-- spec: elab.loop.writes
structure Loop where
  label : Nat
  form : Form
  body : Block

-- spec: elab.loop.writes
def setup : Form → Block
  | .forIn head _ _ => head
  | _ => .action []

-- spec: elab.loop.writes
def test : Form → Block
  | .plain => .action []
  | .whileDo x _ | .forIn _ x _ => x

-- spec: elab.loop.writes
def onFalse : Form → Block
  | .plain => .dead
  | .whileDo _ x | .forIn _ _ x => x

-- spec: elab.loop.writes
def toElse : Form → Block
  | .plain => .dead
  | f => test f

variable (i : Loop)

-- spec: elab.loop.writes
def pass : Block :=
  .followed (test i.form)
    (.branch (.followed i.body (.jump (.again i.label))) (onFalse i.form))

-- spec: elab.loop.writes
def nested : Block := .followed (setup i.form) (.cycle i.label (pass i))

-- spec: elab.loop.writes
inductive Point where
  | top | body | atFalse | after

-- spec: elab.loop.writes
inductive Origin where
  | beforeHead | entered

variable (p : Fact)

-- spec: elab.loop.writes
def Here : Point → Paths
  | .top => Visit i.label (Runs p (pass i))
  | .body => Then (Visit i.label (Runs p (pass i))) (Runs p (test i.form))
  | .atFalse => Then (Visit i.label (Runs p (pass i))) (Runs p (toElse i.form))
  | .after => ThroughLoop i.label (Runs p (pass i))

-- spec: elab.loop.writes
def here (atPoint : Point) : List Route :=
  let rs := scan p (pass i)
  let tops := WrittenVisits.visits i.label rs
  match atPoint with
  | .top => tops
  | .body => WrittenRoute.seq tops (scan p (test i.form))
  | .atFalse => WrittenRoute.seq tops (scan p (toElse i.form))
  | .after => cycles i.label rs

-- spec: elab.loop.writes
theorem reached (k : Point) : Exact (here i p k) (Here i p k) := by
  have h := paths p (pass i)
  have t := to_top i.label h
  cases k
  · exact t
  · exact sequence t (paths _ _)
  · exact sequence t (paths _ _)
  · exact unbounded i.label h

-- spec: elab.loop.writes
def Arrive (o : Origin) (k : Point) : Paths :=
  match o with
  | .beforeHead => Then (Runs p (setup i.form)) (Here i p k)
  | .entered => Here i p k

-- spec: elab.loop.writes
def routes (o : Origin) (k : Point) :=
  match o with
  | .beforeHead => WrittenRoute.seq (scan p (setup i.form)) (here i p k)
  | .entered => here i p k

-- spec: elab.loop.writes
theorem exact_routes (o : Origin) (k : Point) :
    Exact (routes i p o k) (Arrive i p o k) := by
  cases o
  · exact sequence (paths _ _) (reached i p k)
  · exact reached i p k

-- spec: elab.loop.writes
theorem outer : routes i p .beforeHead .after = scan p (nested i) := by
  simp [nested,scan,routes,here]

end Reference.Validity.WrittenLoop
