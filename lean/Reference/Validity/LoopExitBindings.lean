import Reference.Validity.LoopExitCarry

/-! One loop can have many retained bindings. Every binding uses its
own template judgment at the incoming sites. For a permission the
judgment includes explicit ownership and index evidence. Only the
already justified template is assumed, never a new permission. -/
namespace Reference.Validity.LoopExitBindings
open JoinFactMerge

variable {K S E : Type}

-- spec: logic.kept.loop
structure Arm (K S : Type) where
  exit : End
  site : S
  assigns : K → Bool

-- spec: logic.kept.loop
structure Loop (K S : Type) where
  entry : S
  edges : List (Arm K S)
  bindings : List K

variable (gate : Stage (K × S) Unit E)

-- spec: logic.kept.loop
def marked (xs : List (Arm K S)) (k : K) := xs.any fun a => a.assigns k

-- spec: logic.kept.loop
def Assigned (xs : List (Arm K S)) (k : K) := ∃ a ∈ xs, a.assigns k = true

-- spec: logic.kept.loop
theorem marked_iff (xs : List (Arm K S)) (k : K) :
    marked xs k = true ↔ Assigned xs k := List.any_eq_true

-- spec: logic.kept.loop
def meets (k : K) (s : S) := (gate.check (k,s)).isOk

-- spec: logic.kept.loop
theorem met (k : K) (s : S) : meets gate k s = true ↔ gate.valid (k,s) () := by
  rw [← gate.accepts,meets]
  cases gate.check (k,s) with
  | error => simp [Except.isOk,Except.toBool]
  | ok u => cases u; simp [Except.isOk,Except.toBool]

-- spec: logic.kept.loop
def AtTop (i : Loop K S) (k : K) :=
  gate.valid (k,i.entry) () ∧
  ∀ a ∈ i.edges, a.exit = .back → gate.valid (k,a.site) ()

-- spec: logic.kept.loop
def ready (i : Loop K S) (k : K) := meets gate k i.entry && i.edges.all fun a =>
  match a.exit with
  | .back => meets gate k a.site
  | _ => true

-- spec: logic.kept.loop
theorem ready_iff (i : Loop K S) (k : K) :
    ready gate i k = true ↔ AtTop gate i k := by
  simp only [ready,Bool.and_eq_true,met,List.all_eq_true,AtTop]
  refine and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun _ => ?_)
  cases a.exit <;> simp [met]

-- spec: logic.kept.loop
def required (i : Loop K S) := i.bindings.filter (marked i.edges)

-- spec: logic.kept.loop
def run (i : Loop K S) : Except Unit (List K) :=
  if (required i).all (ready gate i) then .ok (required i) else .error ()

-- spec: logic.kept.loop
def Valid (i : Loop K S) (ks : List K) :=
  (∀ k ∈ i.bindings, Assigned i.edges k → AtTop gate i k) ∧
  ks = i.bindings.filter (marked i.edges)

-- spec: logic.kept.loop
theorem ran (i : Loop K S) (ks : List K) : run gate i = .ok ks ↔ Valid gate i ks := by
  rw [run,guard_success,Except.ok.injEq,Valid]
  refine and_congr ?_ eq_comm
  simp only [required,List.all_eq_true,List.mem_filter,marked_iff,ready_iff,and_imp]

-- spec: logic.kept.loop
def stage := Stage.ofDecision (run gate) (Valid gate) (ran gate)

-- spec: logic.kept.loop
theorem body (i : Loop K S) (h : run gate i = .ok ks) :
    (∀ k, k ∈ ks ↔ k ∈ i.bindings ∧ Assigned i.edges k) ∧
    (∀ k ∈ ks, AtTop gate i k) := by
  obtain ⟨all,rfl⟩ := (ran ..).mp h
  simp only [List.mem_filter,marked_iff,and_imp,iff_self,implies_true,true_and]
  exact all

-- spec: logic.kept.loop
theorem order (i : Loop K S) (xs : List (Arm K S)) (same : ∀ a, a ∈ i.edges ↔ a ∈ xs) :
    run gate i = run gate {i with edges := xs} := by
  have names : marked i.edges = marked xs := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [marked_iff,Assigned,same]
  have obligations : ready gate i = ready gate {i with edges := xs} := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [ready_iff,AtTop,same]
  simp only [run,required,names,obligations]
  rfl

/-- On a single declared template this general site obligation is the
versioned entry and all-back-edge contract. -/
-- spec: logic.kept.loop logic.kept logic.version
def proofGate (p : JoinFactFresh.Fact) : Stage (Unit × LoopExitKept.Supply) Unit Unit :=
  Stage.ofDecision (fun x => if LoopExitKept.fits p x.2 then .ok () else .error (ε := Unit) ())
    (fun x _ => LoopExitKept.Current p x.2) (by
      intro x u; cases u; rw [guard_success,and_iff_left rfl,LoopExitKept.fits_iff])

-- spec: logic.kept.loop
def one (i : LoopExitKept.Input) : Loop Unit LoopExitKept.Supply :=
  ⟨i.entry,i.paths.map fun r => ⟨r.edge.exit,r.supply,fun _ => true⟩,[()]⟩

-- spec: logic.kept.loop logic.kept logic.version
theorem specialize (p : JoinFactFresh.Fact) (i : LoopExitKept.Input) :
    AtTop (proofGate p) (one i) () ↔ LoopExitKept.validate p i = true := by
  rw [LoopExitKept.validated]
  simp only [AtTop,one,List.forall_mem_map,LoopExitKept.Invariant]
  rfl

end Reference.Validity.LoopExitBindings
