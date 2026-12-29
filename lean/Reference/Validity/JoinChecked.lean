import Reference.Validity.JoinRows

/-! A jump group has a single inferred shape table. The field and
argument obligations for every predecessor use that same table. -/
namespace Reference.Validity.JoinChecked
open JoinFrame JoinJump JoinHead JoinState JoinRows JoinArguments

-- spec: core.check.join core.check.loop
structure Decl where
  layout : Layout
  frame : Frame
  locals : List Local
  sig : Signature

-- spec: core.check.join core.check.loop
structure Output (S : Type) where
  rows : List Row
  proof : JoinBoundary.Result S

variable {S : Type} (check : Checker S) (site : Site) (d : Decl)

-- spec: core.check.join core.check.loop
def run (es : List (Edge S)) : Except Unit (Output S) := do
  let rows ← infer site d.locals d.sig es
  let checked ← JoinBoundary.accept check d.layout (scope d.frame rows) d.sig (es.map Edge.jump)
  return ⟨rows,checked⟩

-- spec: core.check.join core.check.loop
def Valid (es : List (Edge S)) (o : Output S) :=
  Inferred site d.locals d.sig es o.rows ∧
    JoinBoundary.Valid check d.layout (scope d.frame o.rows) d.sig (es.map Edge.jump) o.proof

-- spec: core.check.join core.check.loop
theorem checked (es : List (Edge S)) (o : Output S) :
    run check site d es = .ok o ↔ Valid check site d es o := by
  simp only [run,bind_ok,inferred,JoinBoundary.accepted,pure,Except.pure,Except.ok.injEq,Valid]
  constructor
  · rintro ⟨_,a,_,b,rfl⟩; exact ⟨a,b⟩
  · rintro ⟨a,b⟩; exact ⟨_,a,_,b,rfl⟩

-- spec: core.check.join core.check.loop
def stage : Stage (List (Edge S)) (Output S) Unit :=
  Stage.ofDecision (run check site d) (Valid check site d) (checked check site d)

-- spec: core.check.join core.check.loop
theorem signature (ok : Valid check site d es o) :
    o.proof.context.fresh.map Prod.fst = d.sig.listed ∧
    o.proof.context.parameters = d.sig.parameters := by
  obtain ⟨a,b,_⟩ := table ok.2.1
  exact ⟨a,b⟩

-- spec: core.check.join core.check.loop
theorem jump (ok : Valid check site d es o) (m : e ∈ es) :
    ∃ out, Admits check (scope d.frame o.rows) d.sig e.jump out :=
  ((JoinBoundary.witnesses ..).mp ⟨o.proof,ok.2⟩).2 _ (List.mem_map_of_mem m)

-- spec: core.check.join core.check.loop
theorem required (ok : Valid check site d es o) (m : e ∈ es)
    {i : Nat} (param : d.sig.parameters[i]? = some t) :
    ∃ vs ty x a b, Current e.jump.now d.sig.listed vs ∧ e.jump.args[i]? = some x ∧
      JoinSubstitute.Reads ⟨vs,e.jump.args.take i⟩ t ty ∧ (check ty x).valid a b := by
  obtain ⟨out,h⟩ := jump check site d ok m
  obtain ⟨ty,x,a,b,hx,r,c⟩ := checked_at _ _ _ h param
  exact ⟨_,_,_,_,_,h.2.1,hx,r,c⟩

-- spec: core.check.join core.check.loop
theorem unlisted (ok : Valid check site d es o) (m : e ∈ es)
    (points : p ∈ d.frame.fields) (whole : Present o.rows p) (unwritten : Frontier d.sig.listed p) :
    e.jump.now.contents p = d.frame.before.contents p := by
  obtain ⟨out,h⟩ := jump check site d ok m
  exact preserved check (scope d.frame o.rows) d.sig h ((remaining ..).mpr ⟨points,whole⟩) unwritten

-- spec: core.check.join core.check.loop
theorem absent (ok : Valid check site d es o) {p : VersionPath.Place}
    (m : (p.home,some ArrivalShape.Shape.moved) ∈ o.rows) :
    p ∉ o.proof.context.fresh.map Prod.fst := by
  rw [(signature check site d ok).1]
  exact no_content ok.1 m

end Reference.Validity.JoinChecked
