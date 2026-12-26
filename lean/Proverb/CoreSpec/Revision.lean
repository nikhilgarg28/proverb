import Proverb.CoreSpec.Kernel

/-!
Body replacement after declaration admission. The hypotheses are about
the inputs of the existing checker, including the scope opened by each
body. The Rust checks on pages, generated declarations, library identity,
erased cycles and store ancestry are separate obligations. This lemma
does not authorize replacing a declaration or skipping those checks.
-/
namespace Proverb.CoreSpec.Kernel.Revision
open Proverb.CoreSpec

/-- Equivalence of the observations used by checkFn and fillFn. -/
structure SameInputs (p q : Program) : Prop where
  signatures : p.fns = q.fns
  opening : logic p = logic q
  scopedLogic : ∀ s, logic {p with scope := s} = logic {q with scope := s}
  declarations : ∀ s, decls {p with scope := s} = decls {q with scope := s}
  search : ∀ s, oracle {p with scope := s} = oracle {q with scope := s}

variable {p q : Program}

theorem check_preserved (h : SameInputs p q) (sig : FnSig KTm KTy) (body : Stmt KTm KTy) :
    checkFn p sig body = checkFn q sig body := by
  unfold checkFn
  simp only [h.opening, h.scopedLogic, h.declarations, h.search]

theorem fill_preserved (h : SameInputs p q) (sig : FnSig KTm KTy) (body : Stmt KTm KTy) :
    fillFn p sig body = fillFn q sig body := by
  unfold fillFn
  simp only [h.opening, h.scopedLogic, h.declarations, h.search]

def Valid (p : Program) (row : String × Stmt KTm KTy) : Prop :=
  ∃ sig, p.fns.lookup row.1 = some sig ∧ checkFn p sig row.2 = .ok ()

/-- Every ordinary body in the new revision has a successful judgment,
even if only the rows absent from the admitted parent were checked. -/
theorem replace_bodies (h : SameInputs p q)
    (old : ∀ row ∈ p.bodies, Valid p row)
    (fresh : ∀ row ∈ q.bodies, row ∉ p.bodies → Valid q row) :
    ∀ row ∈ q.bodies, Valid q row := by
  intro row mem
  by_cases retained : row ∈ p.bodies
  · obtain ⟨sig, name, checked⟩ := old row retained
    exact ⟨sig, h.signatures ▸ name, (check_preserved h sig row.2).symm.trans checked⟩
  · exact fresh row mem retained

end Proverb.CoreSpec.Kernel.Revision
