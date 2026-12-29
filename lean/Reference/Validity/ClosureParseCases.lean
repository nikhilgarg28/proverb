import Reference.Validity.ClosureNames

/-! Local projections of RFC 0123 and 0133 source cases. The same index
can denote different objects in the two namespaces. IDs 7 and 8 name
the intact expression and block results of the ordinary subgrammars. -/
namespace Reference.Validity.ClosureParseCases
open CaptureSyntax ClosureBrace ClosureStart ClosureBody CaptureResolution

-- spec: syntax.closure.needs
def ambiguous : Suffix := ⟨[],[.needs,.left,.other,.right,.brace],some 7,some [3],some 8⟩

-- spec: syntax.closure.needs
theorem match_on_closure :
    (ClosureBody.pipeline { ambiguous with frames := [.head .matchOn] }).check
        ⟨none,none,some [],none⟩ =
      .ok (.closure ⟨none,none,[],none⟩ (.expression 7)) := rfl

-- spec: syntax.closure.needs
theorem name :
    (ClosureBody.pipeline { ambiguous with tokens := [.needs,.left,.other,.right] }).check
        ⟨none,none,some [⟨1,none⟩],none⟩ =
      .ok (.closure ⟨none,none,[⟨1,none⟩],none⟩ (.expression 7)) := rfl

-- spec: syntax.closure.needs
theorem unbraced :
    (ClosureBody.pipeline
      ⟨[],[.needs,.left,.other,.other,.right,.other],none,some [3],none⟩).check
        ⟨none,none,some [⟨1,none⟩],none⟩ = .error (.inr ()) := rfl

-- spec: syntax.closure.needs
theorem nested (h : Head) :
    ClosureBody.parse { ambiguous with
      frames := [.brackets,.head h]
      tokens := [.needs,.left,.left,.other,.right,.brace,.right,.brace] } =
        .ok (.block [3] 8) ∧
    ClosureBody.parse { ambiguous with frames := [.head h,.parens] } =
        .ok (.expression 7) := ⟨rfl,rfl⟩

-- spec: syntax.closure.needs
theorem incomplete :
    ClosureBody.parse { ambiguous with tokens := [.needs,.left,.left,.right,.brace] } =
      .ok (.expression 7) ∧
    ClosureBody.parse { ambiguous with requirements := none } = .error () := ⟨rfl,rfl⟩

-- spec: syntax.capture.entry
def handleName : Raw := ⟨some .plain,some (.name 0)⟩

-- spec: syntax.capture.entry
theorem fact :
    ClosureStart.pipeline.check
      ⟨some [⟨some .shared,some (.name 0)⟩,⟨some .plain,some (.name 1)⟩,
        ⟨some .plain,some (.compound 2)⟩],none,some [⟨3,none⟩],none⟩ =
      .ok (.closure ⟨some [.use .read (.name 0),.use .take (.name 1),.use .take (.compound 2)],
        none,[⟨3,none⟩],none⟩) := rfl

-- spec: syntax.capture.entry fn.capture.entry
def env : Environment := ⟨some 4,fun n => if n = 0 then some 5 else none,
  fun n => if n = 2 then none else some 6,some⟩

-- spec: syntax.capture.entry fn.capture.entry
theorem scope_permission :
    (CaptureResolution.pipeline env).check
      [handleName,⟨some .shared,some (.compound 3)⟩] =
        .ok [.value .take 5,.byType .read 3] := rfl

-- spec: syntax.closure.needs syntax.capture.entry fn.capture.entry
theorem handle :
    (ClosureNames.pipeline env ambiguous).check ⟨some [handleName],none,some [⟨1,none⟩],none⟩ =
      .ok (.closure ⟨some [.use .take (.name 0)],none,[⟨1,none⟩],none⟩
        (.block [3] 8) [.value .take 5]) := rfl

-- spec: fn.capture.entry
theorem shadow :
    (CaptureResolution.pipeline env).check [handleName] = .ok [.value .take 5] := rfl

-- spec: fn.capture.entry
theorem typo :
    (CaptureResolution.pipeline env).check [⟨some .plain,some (.name 2)⟩] =
      .error (.inr ()) := rfl

-- spec: fn.capture.entry
theorem mutable_type :
    (CaptureResolution.pipeline env).check [⟨some .mutable,some (.name 1)⟩] =
      .error (.inr ()) := rfl

-- spec: syntax.capture.entry fn.capture.entry
theorem receiver :
    (CaptureResolution.pipeline env).check [⟨some .mutable,some .receiver⟩] =
      .ok [.mutable 4] ∧
    (CaptureResolution.pipeline env).check [⟨some .exclusive,some .receiver⟩] =
      .ok [.value .write 4] := ⟨rfl,rfl⟩

-- spec: syntax.capture.entry syntax.closure.needs fn.closure.generics
theorem annotations :
    (ClosureBody.pipeline ambiguous).check ⟨some [],some [2],some [⟨1,some 2⟩],some 3⟩ =
      .ok (.closure ⟨some [],some [2],[⟨1,some 2⟩],some 3⟩ (.block [3] 8)) := rfl

end Reference.Validity.ClosureParseCases
