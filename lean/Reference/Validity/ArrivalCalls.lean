import Reference.Validity.ArrivalPlan

/-! Specialize the ordinary cleanup judgment on each predecessor
separately. A call may use the permissions of that predecessor only.
Its output is the store at the jump. -/
namespace Reference.Validity.ArrivalCalls
open ArrivalShape ArrivalMerge ArrivalPlan CleanupRun

variable {V S : Type}

-- spec: values.open.join
structure Way (V S : Type) where
  incoming : Option Shape
  home : V
  store : S

-- spec: values.open.join values.drop.call
def sites (v : V) : Cleanup → List (FieldCleanup.Site V)
  | .skip => []
  | .own => [.own v]
  | .supplied => [.supplied v]

variable (c : Calls V S) (p : Policy)

-- spec: values.open.join values.drop.call
def perform (out : Option Shape) (w : Way V S) : Except Unit S :=
  run c (sites w.home (ArrivalPlan.emit p.duty out w.incoming)) w.store

-- spec: values.open.join values.drop.call
def Step (out : Option Shape) (w : Way V S) (t : S) :=
  ∃ k, Owes p.duty out w.incoming k ∧ Run c (sites w.home k) w.store t

-- spec: values.open.join values.drop.call
theorem performed (out : Option Shape) (w : Way V S) (t : S) :
    perform c p out w = .ok t ↔ Step c p out w t := by
  simp only [perform,stepped,Step,← due]
  exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩

-- spec: values.open.join values.drop.call
def compile (ws : List (Way V S)) : Except Unit (Plan × List S) := do
  let layout ← (check p (ws.map Way.incoming)).mapError (fun _ => ())
  let after ← ws.mapM (perform c p layout.result)
  return (layout,after)

-- spec: values.open.join values.drop.call
def Compiles (ws : List (Way V S)) (out : Plan × List S) :=
  Valid p (ws.map Way.incoming) out.1 ∧ Each (Step c p out.1.result) ws out.2

-- spec: values.open.join values.drop.call
theorem compiled (ws : List (Way V S)) (out : Plan × List S) :
    compile c p ws = .ok out ↔ Compiles c p ws out := by
  have initial (q : Plan) : (check p (ws.map Way.incoming)).mapError (fun _ => ()) = .ok q ↔
      Valid p (ws.map Way.incoming) q := by
    rw [← checked]; cases check p (ws.map Way.incoming) <;> simp [Except.mapError]
  have all (q : Option Shape) :=
    traverse (perform c p q) (Step c p q) ws (fun w _ => performed c p q w)
  rcases out with ⟨layout,ts⟩
  simp only [Compiles,compile,bind_ok,initial,all,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,_,k,rfl,rfl⟩; exact ⟨h,k⟩
  · exact fun ⟨h,k⟩ => ⟨_,h,_,k,rfl,rfl⟩

-- spec: values.open.join values.drop.call
def stage : Stage (List (Way V S)) (Plan × List S) Unit :=
  Stage.ofDecision (compile c p) (Compiles c p) (compiled c p)

-- spec: values.open.join values.drop.call
theorem unavailable (s : S) (v : V) (own : p.duty = .own)
    (bad : (c.written v).rejects s ()) :
    ¬ ∃ t, Step c p (some .moved) ⟨some .whole,v,s⟩ t := by
  rintro ⟨t,k,h,run⟩
  have eq := h.1.mpr ⟨own,rfl,rfl⟩
  subst k
  exact missing_need c s [] [] s .nil bad ⟨_,run⟩

end Reference.Validity.ArrivalCalls
