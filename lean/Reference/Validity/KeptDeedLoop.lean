import Reference.Validity.KeptDeedCheck
import Reference.Validity.LoopExitBindings

/-! Specialize the generic loop judgment to retained permissions.
A site is the row of sole ownership slots supplied by the incoming
ownership context. Checking the loop head inspects rather than consumes
those incoming values. The assignment judgment alone transfers ownership. -/
namespace Reference.Validity.KeptDeedLoop
open KeptDeedCheck KeptDeedBind LoopExitBindings

-- spec: logic.kept.deed logic.kept.loop
abbrev Row := Nat → Input

variable (templates : Nat → Template)

-- spec: logic.kept.deed logic.kept.loop
def test (x : Nat × Row) : Except Failure Unit :=
  (KeptDeedCheck.run (templates x.1) (x.2 x.1)).map fun _ => ()

-- spec: logic.kept.deed logic.kept.loop
def Present (k : Nat) (row : Row) :=
  ∃ o, KeptDeedCheck.Valid (templates k) (row k) o

-- spec: logic.kept.deed logic.kept.loop
theorem tested (x : Nat × Row) (u : Unit) :
    test templates x = .ok u ↔ Present templates x.1 x.2 := by
  cases u
  simp only [test,Present,← KeptDeedCheck.ran]
  cases KeptDeedCheck.run (templates x.1) (x.2 x.1) <;> simp [Except.map]

-- spec: logic.kept.deed logic.kept.loop
def gate :=
  Stage.ofDecision (test templates) (fun x _ => Present templates x.1 x.2)
    (tested templates)

-- spec: logic.kept.deed logic.kept.loop
def stage := LoopExitBindings.stage (gate templates)

-- spec: logic.kept.deed logic.kept.loop
def Ready (i : Loop Nat Row) (ks : List Nat) :=
  (∀ k ∈ i.bindings, (∃ e ∈ i.edges, e.assigns k = true) →
    Present templates k i.entry ∧
    ∀ e ∈ i.edges, e.exit = .back → Present templates k e.site) ∧
  ks = i.bindings.filter (marked i.edges)

-- spec: logic.kept.deed logic.kept.loop
theorem checked (i : Loop Nat Row) (ks : List Nat) :
    (stage templates).check i = .ok ks ↔ Ready templates i ks :=
  (stage templates).accepts i ks

-- spec: logic.kept.deed logic.kept.loop perm.value
theorem exists_at_top (i : Loop Nat Row) (ks : List Nat)
    (h : (stage templates).check i = .ok ks) (m : k ∈ ks) (r : Row)
    (site : r = i.entry ∨ ∃ e ∈ i.edges, e.exit = .back ∧ r = e.site) :
    ∃ a, (r k).arg = .present a ∧
      KeptDeedCheck.run (templates k) (r k) =
        .ok ⟨none,update (templates k) (r k).now a.id⟩ := by
  obtain ⟨all,rfl⟩ := (checked ..).mp h
  obtain ⟨decl,touched⟩ := List.mem_filter.mp m
  have both := all k decl ((marked_iff ..).mp touched)
  have has : Present templates k r := by
    rcases site with rfl|⟨e,mem,b,rfl⟩
    · exact both.1
    · exact both.2 e mem b
  obtain ⟨o,ok⟩ := has
  have out := (KeptDeedCheck.ran ..).mpr ok
  generalize r k = arg at out ⊢
  cases (KeptDeedCheck.ran ..).mp out
  exact ⟨_,rfl,out⟩

-- spec: logic.kept.deed logic.kept.loop
theorem no_implicit (i : Loop Nat Row) (ks : List Nat)
    (h : (stage templates).check i = .ok ks) (m : k ∈ ks) :
    (i.entry k).arg ≠ .omitted ∧
    ∀ e ∈ i.edges, e.exit = .back → (e.site k).arg ≠ .omitted := by
  have no (r : Row) (p : r = i.entry ∨ ∃ e ∈ i.edges, e.exit = .back ∧ r = e.site) :
      (r k).arg ≠ .omitted := by
    obtain ⟨a,eq,_⟩ := exists_at_top templates i ks h m r p
    rw [eq]; intro contra; cases contra
  exact ⟨no _ (.inl rfl), fun e mem back => no _ (.inr ⟨e,mem,back,rfl⟩)⟩

end Reference.Validity.KeptDeedLoop
