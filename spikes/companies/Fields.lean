import Arena
namespace Companies.Partial

/-- An independent Company for one field. The full field's payload may
    own any collection of disjoint cells. Its sibling is outside this exchange. -/
inductive Status where | missing | present
  deriving DecidableEq
open Status

def emptyAssets : Assets := fun _ => 0

def charter (x : Payload) (p : Stakes Status) (a : Assets) :=
  (p missing = 1 ∧ p present = 0 ∧ a = emptyAssets) ∨
  (p missing = 0 ∧ p present = 1 ∧ a = x.owns)

theorem fill (x : Payload) (valid : ∀ i, x.owns i ≤ 1) :
    Exchange (charter x) (issue missing) x.owns (issue present) emptyAssets := by
  intro f s ok
  simp [charter,issue] at ok
  obtain ⟨hm,hp,rfl⟩ := ok
  refine ⟨x.owns, by simp [charter,issue,hm,hp],?_,?_⟩
  · intro i; simpa [emptyAssets] using valid i
  · funext i; simp [emptyAssets]

theorem extract (x : Payload) (valid : ∀ i, x.owns i ≤ 1) :
    Exchange (charter x) (issue present) emptyAssets (issue missing) x.owns := by
  intro f s ok
  simp [charter,issue] at ok
  obtain ⟨hm,hp,rfl⟩ := ok
  refine ⟨emptyAssets,by simp [charter,issue,hm,hp],?_,?_⟩
  · intro i; simpa [emptyAssets] using valid i
  · funext i; simp [emptyAssets]

theorem finishRequiresBoth (p : Pair) :
    (finish p).isSome = true ↔
      p.1.isSome = true ∧ p.2.isSome = true := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> simp [finish]

/-- The outstanding state and the actual field contents must agree,
    even if both payloads happen to carry no cell permissions. -/
def matchesField (x : Payload) (v : Option Payload) (p : Stakes Status) :=
  charter x p (holdings v) ∧ (v = some x ∧ p present = 1 ∨ v = none ∧ p missing = 1)

theorem finishFromShares {x y : Payload} {a b : Option Payload}
    {p q : Stakes Status} (l : matchesField x a p) (r : matchesField y b q) :
    finish (a,b) = some (x,y) ↔ p present = 1 ∧ q present = 1 := by
  rw [complete]
  simp [matchesField,charter] at *
  grind

end Companies.Partial
