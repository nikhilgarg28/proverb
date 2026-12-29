import Reference.Validity.ClosureInference
import Reference.Validity.BorrowCases

/-! The method fact is the bound on an arbitrary argument, not the
index at the example's single call site. The missing-fact case has a
countermodel even though the call in the program uses index 2. -/
namespace Reference.Validity.ClosureMethodCases
open ClosureOwn ClosureMethod
open BorrowCases (journal cache)
open UnitOperand (Need)

-- spec: fn.closure.needs.method
def meaning (p i : Nat) : Prop := i < p

-- spec: fn.closure.needs.method
theorem fact :
    (inheritAll [0] [.fact 4]).parameters = [0] ∧
    Entails meaning (inheritAll [0] [.fact 4]).facts 4 :=
  ⟨rfl,fun _ h => h 4 List.mem_cons_self⟩

-- spec: fn.closure.needs.method
theorem no_fact :
    ¬ Entails meaning (inheritAll [0] []).facts 4 := by
  intro h
  exact (Nat.lt_irrefl 4) (h 4 (by intro _ mem; cases mem))

-- spec: fn.closure.needs.method thread.start
def job : Context := inheritAll [] [.permission ⟨journal,.read⟩,.permission ⟨cache,.write⟩]

-- spec: fn.closure.needs.method fn.closure.needs.type thread.start
theorem inherited :
    job.permissions = [⟨journal,.read⟩,⟨cache,.write⟩] ∧
    prepare job [⟨some 7,⟨cache,.write⟩⟩] = [(.inherited,⟨some 7,⟨cache,.write⟩⟩)] ∧
    ClosureRoute.route [] (others job [⟨some 7,⟨cache,.write⟩⟩]) = .ok [] ∧
    ClosureRoute.route [] (others job [⟨none,⟨journal,.write⟩⟩]) = .error () ∧
    ClosureRoute.route [] (others job [⟨none,⟨.atom (.permission 9),.read⟩⟩]) = .error () := by
  have repeatName := alias_of (formed [] [.permission ⟨journal,.read⟩,.permission ⟨cache,.write⟩])
    (q := ⟨cache,.write⟩) (List.mem_cons_of_mem _ List.mem_cons_self) 7 []
  have badMode : classify job ⟨none,⟨journal,.write⟩⟩ = (.additional,⟨none,⟨journal,.write⟩⟩) :=
    (classified ..).mpr (.additional (by simp [job,inheritAll,journal,cache]))
  have other : classify job ⟨none,⟨.atom (.permission 9),.read⟩⟩ =
      (.additional,⟨none,⟨.atom (.permission 9),.read⟩⟩) :=
    (classified ..).mpr (.additional (by simp [job,inheritAll,journal,cache]))
  refine ⟨rfl,repeatName.1,?_,?_,?_⟩
  · unfold job; rw [repeatName.2]; rfl
  · rw [others,prepare,List.map_cons,badMode]; rfl
  · rw [others,prepare,List.map_cons,other]; rfl

-- spec: fn.closure.needs.type
theorem no_destination :
    ClosureRoute.route [⟨0,.write,none⟩] [⟨journal,.read⟩] = .error () := rfl

-- spec: fn.closure.needs.type
theorem ambiguous :
    ClosureRoute.route [⟨0,.read,some journal⟩,⟨1,.read,some cache⟩] [⟨journal,.read⟩] =
      .error () := rfl

-- spec: fn.closure.needs.type
theorem ordering :
    ClosureRoute.select .read [⟨journal,.read⟩,⟨journal,.write⟩,⟨cache,.read⟩,⟨journal,.read⟩] =
      [journal,cache,journal] ∧
    ClosureInference.pack [journal,.tuple [],.tuple [cache,journal]] =
      .tuple [journal,.tuple [],.tuple [cache,journal]] := ⟨rfl,rfl⟩

end Reference.Validity.ClosureMethodCases
