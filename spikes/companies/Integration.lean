import Arena

namespace Companies.Arena
open Proverb Phase

/-- The slot or the caller has the cell. All other heap blocks are unrestricted. -/
def slotState (i : Cell) (r : Cell → Nat) (st : MState) (ps : Perms)
    (g : Nat) (k : Phase) (external : Nat) :=
  At i balanced (issue (g,k)) (single i (units k)) ∧
  Fits r st ps (single i (units k + external))

theorem step {i : Cell} {r : Cell → Nat} {st : MState} {ps : Perms}
    {g g' x y : Nat} {k k' : Phase}
    (cert : Exchange (At i balanced) (issue (g,k)) (single i x)
       (issue (g',k')) (single i y))
    (before : slotState i r st ps g k x) (qty : units k + x = units k' + y) :
    slotState i r st ps g' k' y := by
  let z : Stakes Tag := fun _ => 0
  have zero (p : Stakes Tag) : p + z = p := by funext j; simp [z]
  have e : single i (units k) + single i x = single i (units k') + single i y := by
    funext j
    by_cases same : j = i <;> simp [single,same,qty]
  have h := applyExchange (f := z) cert (by rw [zero]; exact before.1) e
  rw [zero] at h
  exact ⟨h,qty ▸ before.2⟩

theorem roundTrip (i : Cell) (g : Nat) (r : Cell → Nat) (st : MState)
    (ps : Perms) (owns : Fits r st ps (single i 1)) (v : Int) :
    ∃ old tmp after,
      slotState i r st ps g onLoan 1 ∧ State i r st ps opened 0 1 ∧
      callTrusted "take" [.ptr (r i)] st = .ok (old,tmp) ∧
      callTrusted "init" [.ptr (r i),.int v] tmp = .ok (.unit,after) ∧
      State i r after ps returned 0 1 ∧ slotState i r after ps g stored 0 ∧
      slotState i r after ps (g+1) vacant 1 ∧ access i (g+1) stored ⟨i,g⟩ = false ∧
      (∀ j, j ≠ r i → after.heap[j]? = st.heap[j]?) ∧
      callTrusted "read" [.ptr (r i)] after = .ok (.int v,after) := by
  have init : slotState i r st ps g vacant 1 :=
    ⟨⟨0,⟨g,vacant,rfl,rfl⟩,rfl⟩,owns⟩
  have full := step (insert i g) init rfl
  have loan := step (lend i g) full rfl
  obtain ⟨old,tmp,after,edit,tk,ins,returnedState,away,read⟩ := recover i r st ps loan.2 v
  have returnedLoan : slotState i r after ps g onLoan 1 := by
    have e : single i 0 + single i 1 = single i 1 := by funext j; simp [single]
    exact ⟨loan.1, e ▸ returnedState.2⟩
  have back := step (giveBack i g) returnedLoan rfl
  have gone := step (remove i g) back rfl
  exact ⟨old,tmp,after,loan,edit,tk,ins,returnedState,back,gone,stale i g,away,read⟩

def heap : MState := { heap := #[some (.int 42),some (.int 7)] }
def permission : Perms := fun j => if j = 0 then some .pointsTo else none

/-- Concrete inhabited input to roundTrip, with a second unrelated block. -/
theorem witness : Fits Cell.slot heap permission (single ⟨1,0⟩ 1) := by
  refine ⟨?_,?_,?_⟩
  · intro i j hi hj _
    simp [single] at hi hj
    exact hi.trans hj.symm
  · intro b k hb
    by_cases e : b = 0
    · subst b
      simp [permission] at hb
      subst k
      exact ⟨.int 42,rfl,by simp [Val.isEmpty]⟩
    · simp [permission,e] at hb
  · intro c
    by_cases e : c = (⟨1,0⟩ : Cell) <;> simp [single,e,permission]

end Companies.Arena
