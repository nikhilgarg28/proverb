import Reference.Validity.CaptureBounds

/-! RFC 0123 examples. The index or n is home 7, the proof h is 8,
the array is 9. A fact's dependency is rewritten to the slot selected
by the earlier capture, even when its home and slot numbers differ. -/
namespace Reference.Validity.CaptureFactCases
open CaptureEvidence CaptureFacts CaptureTypes CaptureBounds VersionRead VersionPath
open CaptureResolution (Binding)
open CaptureHistory (initial Step)

-- spec: fn.capture.about fn.capture.fact
def index : Place := ⟨7,[]⟩

-- spec: fn.capture.about fn.capture.fact
def xs : Binding := .value .read 9

-- spec: fn.capture.about fn.capture.fact
def i : Binding := .value .take 7

-- spec: fn.capture.about fn.capture.fact
def assertion (n : Nat) : Binding := .byType .take n

-- spec: fn.capture.about fn.capture.fact
def schema : Schema
  | .byType _ n => ⟨.proof,below index n⟩
  | .value _ 8 | .mutable 8 => ⟨.proof,below index 4⟩
  | _ => ⟨.data,.rigid 10⟩

-- spec: fn.capture.fact
def zero : Versions := fun _ => 0

-- spec: fn.capture.fact
def branch : Site := ⟨zero,fun _ => none,CaptureBounds.stage (fun _ => none)
  [read zero (below index 4)]⟩

-- spec: fn.capture.fact
def given : Site := ⟨zero,
  fun n => if n = 8 then some (read zero (below index 4)) else none,
  CaptureBounds.stage (fun _ => none) []⟩

-- spec: fn.capture.fact fn.capture.about
def known : Fact :=
  ⟨⟨assertion 4,below ⟨1,[]⟩ 4⟩,.synthesized (.ordinary 0)⟩

-- spec: fn.capture.fact fn.capture.entry
def env : CaptureResolution.Environment :=
  ⟨none,fun n => if n = 7 ∨ n = 8 ∨ n = 9 then some n else none,fun _ => none,some⟩

-- spec: fn.capture.fact fn.capture.entry
def inputs : List CaptureSyntax.Raw :=
  [⟨some .shared,some (.name 9)⟩,⟨some .plain,some (.name 7)⟩]

-- spec: fn.capture.fact fn.capture.about fn.capture.entry
theorem branch_fact :
    (fromSource schema branch env).check (inputs ++ [⟨some .plain,some (.compound 4)⟩]) =
      .ok [known] := by cbv

-- spec: fn.capture.fact fn.capture.entry
theorem named :
    (fromSource schema given env).check (inputs ++ [⟨some .plain,some (.name 8)⟩]) =
      .ok [⟨⟨.value .take 8,below ⟨1,[]⟩ 4⟩,.named 8⟩] := by cbv

-- spec: fn.capture.fact
theorem unproved :
    (CaptureFacts.pipeline schema { branch with hole := given.hole }).check
      [xs,i,assertion 4] = .error (.inr ()) ∧
    ¬∀ value, trueAt value (read zero (below index 4)) := by
  exact ⟨by cbv,counterexample _ _ _⟩

-- spec: fn.capture.about
theorem mutable_index :
    (CaptureTypes.stage schema).check [xs,.value .write 7,assertion 4] = .error () ∧
    (CaptureTypes.stage schema).check [xs,.mutable 7,assertion 4] = .error () := by cbv

-- spec: fn.capture.about
theorem unlisted :
    let d : Schema := fun b => match b with
      | .byType _ _ => ⟨.proof,.app (.app (.rigid 0) (.ref index)) (.ref ⟨10,[]⟩)⟩
      | _ => schema b
    (CaptureTypes.stage d).check [i,assertion 4] = .error () ∧
    (CaptureTypes.stage d).check [i,assertion 4,.value .take 10] = .error () := by cbv

-- spec: fn.capture.about
theorem type_entry :
    let d : Schema := fun b => match b with
      | .byType _ 0 => ⟨.data,.app (.rigid 3) (.ref ⟨7,[2]⟩)⟩
      | _ => ⟨.data,.rigid 5⟩
    (CaptureTypes.stage d).check [.byType .read 7,.byType .read 0] = .error () ∧
    (CaptureTypes.stage d).check [.value .read 7,.byType .read 0] =
      .ok [⟨.value .read 7,.rigid 5⟩,⟨.byType .read 0,.app (.rigid 3) (.ref ⟨0,[2]⟩)⟩] := by cbv

-- spec: fn.capture.fact logic.version
theorem older :
    (CaptureFacts.pipeline schema { given with now := write index zero }).check
      [xs,i,.value .take 8] = .error (.inr ()) := by cbv

-- spec: fn.capture.fact logic.version
theorem no_fallback :
    let now := write index zero
    let s := { given with
      now := now
      hole := CaptureBounds.stage (fun _ => none) [read now (below index 4)] }
    (CaptureFacts.pipeline schema s).check [xs,i,.value .take 8] = .error (.inr ()) ∧
    (CaptureFacts.pipeline schema s).check [xs,i,assertion 4] = .ok [known] := by cbv

-- spec: fn.capture.fact fn.capture.about
theorem borrowed :
    (CaptureFacts.pipeline schema branch).check [i,.byType .read 4] = .error (.inr ()) ∧
    (CaptureFacts.pipeline schema branch).check [i,.byType .write 4] = .error (.inr ()) := by cbv

-- spec: fn.capture.fact
theorem data_only :
    let d : Schema := fun _ => ⟨.data,.rigid 1⟩
    (CaptureFacts.pipeline d branch).check [.value .take 1,.byType .read 2] = .ok [] := by cbv

-- spec: fn.capture.fact
def constant : Site := ⟨zero,fun _ => none,CaptureBounds.stage
  (fun a => if a = (index,0) then some 1 else none) []⟩

-- spec: fn.capture.fact
def copied : Fact := ⟨⟨assertion 9,below ⟨0,[]⟩ 9⟩,.synthesized (.ordinary 1)⟩

-- spec: fn.capture.fact
def value (a : Place × Nat) : Nat := if a = (index,0) then 1 else 4294967295

-- spec: fn.capture.fact
theorem copy : (CaptureFacts.pipeline schema constant).check [i,assertion 9] = .ok [copied] := by
  cbv

-- spec: fn.capture.fact fn.capture.about logic.version
theorem after_copy :
    let bs := [i,assertion 9]
    let view := initial bs zero
    Steps (Step bs) view view ∧
    value (index,write index zero index) = 4294967295 ∧
    value (view ⟨0,[]⟩) + 1 = 2 ∧ trueAt value (subst view copied.field.inside) := by
  intro bs view
  have path : Steps (Step bs) view view :=
    .next (.outside index (by simp [bs,i,assertion])) (.next .call .refl)
  have valid := (captured ..).mp copy
  have trust : Sound constant (trueAt value) := by
    apply sound_site
    · intro a k h
      change (if a = (index,0) then some 1 else none) = some k at h
      split at h
      · next e => rw [value,ite_eq_left e]; cases h; rfl
      · cases h
    · intro _ m; cases m
    · intro _ _ m; cases m
  exact ⟨path,by cbv,by cbv,CaptureFacts.sound trust valid path copied List.mem_cons_self⟩

end Reference.Validity.CaptureFactCases
