import Reference.Validity.ArrivalExamples
import Reference.Validity.DropExamples

/-! A loop exits via two breaks. The first consumed the value and
the second must drop it. Only the store at the second break can
discharge the call, regardless of which other paths could do so. -/
namespace Reference.Validity.ArrivalCleanup
open ArrivalExamples ArrivalCalls DropExamples

-- spec: values.open.join values.drop.call
def visits (left right : List Nat) : List (Way Nat (List Nat)) :=
  [⟨some .moved,0,left⟩,⟨some .whole,0,right⟩]

-- spec: values.open.join values.drop.call
theorem permission :
    compile (environment file) tracked (visits [] [0,1]) =
      .ok (⟨some .moved,[.skip,.own]⟩,[[],[0,1]]) ∧
    compile (environment file) tracked (visits [0,1] [1]) = .error () := ⟨rfl,rfl⟩

-- spec: values.open.join
def mark (v : Nat) : Stage (List Nat) (List Nat) Unit :=
  Stage.ofDecision (fun xs => Except.ok (ε := Unit) (v :: xs))
    (fun xs ys => v :: xs = ys) (fun _ _ => Except.ok.injEq .. |>.to_iff)

-- spec: values.open.join values.drop.call
theorem before_exit :
    compile ⟨mark,mark⟩ tracked (visits [] []) =
      .ok (⟨some .moved,[.skip,.own]⟩,[[],[0]]) ∧
    compile ⟨mark,mark⟩ free (visits [] []) =
      .ok (⟨some .moved,[.skip,.skip]⟩,[[],[]]) ∧
    compile ⟨mark,mark⟩ ticket (visits [] []) = .error () := ⟨rfl,rfl,rfl⟩

end Reference.Validity.ArrivalCleanup
