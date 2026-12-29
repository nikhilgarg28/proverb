import Reference.Validity.LawGraph

/-! The graph contains precisely the selected dependencies of the
supplied plan. This includes completeness for references reached
through repeated, projected or permuted evidence arguments. -/
namespace Reference.Validity.LawTrace
open LawTarget LawReference LawGraph
open StrategyCycle (Kind Edge)

-- spec: core.check.generic-logic
def Needs (p : Plan) (k t : Key) (kind : Kind) :=
  k ∈ p.keys ∧ ∃ r ∈ p.refs k.decl, Uses p.context k r (.needs t kind)

-- spec: core.check.generic-logic
theorem accounted (p : Plan) (ds : List Edge) (ok : Builds p ds)
    (k : Key) (r : Ref) (atSite : (k,r) ∈ sites p) :
    ∃ chunk, Emits p (k,r) chunk ∧ ∀ e ∈ chunk, e ∈ ds := by
  obtain ⟨chunks,steps,rfl⟩ := ok
  generalize sites p = xs at steps atSite
  induction steps with
  | nil => contradiction
  | @cons x y _ _ head _ ih =>
    rw [List.flatten_cons]
    rcases List.mem_cons.mp atSite with rfl | later
    · exact ⟨_,head,fun _ h => List.mem_append_left _ h⟩
    · obtain ⟨z,h,seen⟩ := ih later
      exact ⟨z,h,fun e g => List.mem_append_right _ (seen e g)⟩

-- spec: core.check.generic-logic
theorem included (p : Plan) (ds : List Edge) (ok : Builds p ds)
    (k t : Key) (kind : Kind) (need : Needs p k t kind) :
    t ∈ p.keys ∧ link p k t kind ∈ ds := by
  obtain ⟨h,r,mem,u⟩ := need
  have yes := (used ..).mpr u
  obtain ⟨_,emitted,sub⟩ := accounted _ _ ok k r ((present ..).mpr ⟨h,mem⟩)
  rcases emitted with ⟨no,_⟩ | ⟨a,b,hit,found,rfl⟩
  · cases Except.ok.inj (yes.symm.trans ((used ..).mpr no))
  · cases Except.ok.inj (yes.symm.trans ((used ..).mpr hit))
    exact ⟨found,sub _ (.head _)⟩

-- spec: core.check.generic-logic
theorem generated (p : Plan) (ds : List Edge) (ok : Builds p ds) (e : Edge) :
    e ∈ ds ↔ ∃ k t kind, Needs p k t kind ∧ e = link p k t kind := by
  constructor
  · obtain ⟨chunks,steps,rfl⟩ := ok
    suffices ∀ xs ys, Each (Emits p) xs ys → (∀ q ∈ xs, q ∈ sites p) →
        e ∈ ys.flatten → ∃ k t kind, Needs p k t kind ∧ e = link p k t kind from
      this _ _ steps (fun _ h => h)
    intro xs ys each
    induction each with
    | nil => simp
    | @cons x y xs ys first _ ih =>
      intro sub mem
      rw [List.flatten_cons] at mem
      rcases List.mem_append.mp mem with h|h
      · rcases x with ⟨k,r⟩
        obtain ⟨here,ref⟩ := (present ..).mp (sub (k,r) (.head _))
        rcases first with ⟨_,rfl⟩|⟨t,kind,uses,_,rfl⟩
        · contradiction
        · exact ⟨k,t,kind,⟨here,r,ref,uses⟩,List.mem_singleton.mp h⟩
      · exact ih (fun q a => sub q (.tail _ a)) h
  · rintro ⟨k,t,kind,need,rfl⟩
    exact (included p ds ok k t kind need).2

-- spec: core.check.generic-logic
theorem missing (p : Plan) (k t : Key) (kind : Kind) (need : Needs p k t kind)
    (absent : t ∉ p.keys) : build p = .error () := by
  cases h : build p with
  | error => rfl
  | ok ds => exact (absent (included p ds ((built ..).mp h) k t kind need).1).elim

end Reference.Validity.LawTrace
