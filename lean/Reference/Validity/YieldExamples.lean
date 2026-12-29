import Reference.Validity.YieldBind
import Reference.Validity.YieldConsumer
import Reference.Validity.SepCases

/-! Origins at the resolved return sites. The term environment
for separation in these examples supplies the closed integer facts. -/
namespace Reference.Validity.YieldExamples
open YieldOrigin YieldBase YieldColumns YieldReturn
open SepPath

-- spec: fn.accessor.origin core.check.accessor-def
def scope (x : Root) : Scope := ⟨fun _ => .direct x,⟨[0],fun _ => []⟩,[],SepCases.solve⟩

-- spec: fn.accessor.origin core.check.accessor-def
def parent := scope (.parameter 0 .write)

-- spec: fn.accessor.origin core.check.accessor-def
def shared := scope (.parameter 0 .read)

-- spec: fn.accessor.origin core.check.accessor-def
def atName (i : Nat) : Place := ⟨i,[]⟩

-- spec: fn.accessor.origin core.check.accessor-def
def a : Place := ⟨0,[.field 0]⟩

-- spec: fn.accessor.origin core.check.accessor-def
def b : Place := ⟨0,[.field 1]⟩

-- spec: fn.accessor.origin core.check.accessor-def
def one (m : Loan) (p : Place) : View := ⟨[(m,p)],[]⟩

-- spec: fn.accessor.origin core.check.accessor-def
theorem choose (i : Nat) :
    (YieldReturn.stage shared [some .shared]).check [.place ⟨0,[.field i]⟩] =
      .ok (one .shared ⟨0,[.field i]⟩) := by rfl

-- spec: fn.accessor.origin core.check.accessor-def
theorem frozen :
    (YieldReturn.stage shared [some .shared]).check [.place ⟨0,[.elem 1]⟩] =
      .ok (one .shared ⟨0,[.elem 1]⟩) ∧
    (YieldReturn.stage shared [some .shared]).check [.place ⟨0,[.elem 0]⟩] =
      .ok (one .shared ⟨0,[.elem 0]⟩) ∧
    ([7,42][1]? = some 42 ∧ [7,42][0]? = some 7) := by exact ⟨rfl,rfl,rfl,rfl⟩

-- spec: fn.accessor.origin core.check.accessor-def
theorem bad :
    (YieldReturn.stage (scope (.local 0)) [some .shared]).check [.place (atName 0)] =
      .error (.inl (.inr ())) := by rfl

-- spec: fn.accessor.origin core.check.accessor-def
theorem renamed :
    (YieldReturn.stage (YieldBind.reserve (scope (.local 0)) 1 .shared (atName 0))
      [some .shared]).check [.place (atName 1)] = .error (.inl (.inr ())) := by rfl

-- spec: fn.accessor.origin core.check.accessor-def
theorem selector (proof : Nat) :
    (YieldReturn.stage (YieldBind.reserve (scope (.local 0)) 1 .shared (atName 0))
      [some .shared,none]).check [.place (atName 1),.value proof] =
      .error (.inl (.inr ())) := by rfl

-- spec: fn.accessor.origin core.check.accessor-def
theorem immutable (k : Permanent) (i : Nat) :
    (YieldOrigin.stage .shared).check (.direct (.permanent k i)) = .ok (.direct (.permanent k i)) ∧
    (YieldOrigin.stage .exclusive).check (.direct (.permanent k i)) = .error () := by
  exact ⟨rfl,rfl⟩

-- spec: fn.accessor.origin core.check.accessor-def
theorem permission :
    (YieldOrigin.stage .exclusive).check (.direct (.storage 0 .needs .write)) =
      .ok (.direct (.storage 0 .needs .write)) ∧
    (YieldOrigin.stage .shared).check (.direct (.storage 1 .parameter .read)) =
      .ok (.direct (.storage 1 .parameter .read)) ∧
    (YieldOrigin.stage .exclusive).check (.direct (.storage 1 .owned .write)) = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: fn.accessor.origin core.check.accessor-def
theorem demoted :
    (YieldOrigin.stage .exclusive).check
      (.alias .shared (.direct (.parameter 0 .write))) = .error () := by rfl

-- spec: fn.accessor.origin core.check.accessor-def
theorem no_backing :
    (YieldOrigin.stage .exclusive).check
      (.call .exclusive [(.shared,.direct (.parameter 0 .write))]) = .error () := by rfl

-- spec: fn.accessor.origin core.check.accessor-def
theorem second_local :
    (YieldOrigin.stage .exclusive).check
      (.call .exclusive [(.exclusive,.direct (.parameter 0 .write)),(.shared,.direct (.local 1))]) =
      .error () := by rfl

end Reference.Validity.YieldExamples
