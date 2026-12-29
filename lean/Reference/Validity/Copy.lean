import Reference.Validity.Read

/-! The complete copy inference step, parameterized by place lookup and the
declaration's Copy classification. The two characterizations expose where
these dependencies have to agree to obtain a whole-checker theorem. -/
namespace Reference.Validity.Copy
open Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm] (K : Logic Tm LT) (D : Decls Tm LT)
    (S : State Tm LT) (p : Place Tm LT) (T : CTy Tm LT) (t : Tm) (S' : State Tm LT)

-- spec: core.check.copy core.ctx.unsized core.check.hold
theorem derivation :
    OperandOk K D S (.copy p) T t S' ↔ S' = S ∧ D.copy T ∧ T.unsized = false ∧
      ∃ rp, PlaceOk K D S p rp T (.whole t) ∧ S.canRead K rp := by
  constructor
  · intro ok
    cases ok with
    | copy place copy sized access => exact ⟨rfl, copy, sized, _, place, access⟩
  · rintro ⟨rfl, copy, sized, _, place, access⟩
    exact .copy place copy sized access

variable [DecidableEq LT] (O : Oracle Tm LT) (g g' : Gen Tm LT)

-- spec: core.check.copy core.ctx.unsized core.check.hold
theorem checked (classes : ∀ U, O.copy U = true ↔ D.copy U) :
    Operands.one K D O S g (.copy p) = .ok ((T, t, S'), g') ↔
      S' = S ∧ D.copy T ∧ T.unsized = false ∧ ∃ rp,
        (place K D O S p).run g = .ok ((rp, T, .whole t), g') ∧ S.canRead K rp := by
  rw [Read.copy_run, bind_ok]
  constructor
  · rintro ⟨⟨⟨rp,U,c⟩,gs⟩, found, step⟩
    cases c <;> simp only [Read.copyResult] at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact ⟨rfl, (classes _).mp (by simp_all), by simp_all, rp, observed_ok.mp found,
      (Access.read ..).mp (by simp_all)⟩
  · rintro ⟨rfl, cl, sized, rp, found, access⟩
    exact ⟨_, observed_ok.mpr found, by simp [Read.copyResult, (classes T).mpr cl, sized,
      (Access.read ..).mpr access]⟩

open Kernel in
-- spec: core.check.copy core.ctx.unsized core.check.hold
theorem kernel (P : Program) (S : State KTm KTy) (p : Place KTm KTy)
    (T : Ty) (t : KTm) (S' : State KTm KTy) (g g' : Gen KTm KTy) :
    Operands.one (logic P) (decls P) (oracle P) S g (.copy p) = .ok ((T,t,S'),g') ↔
      S' = S ∧ isCopy P T = true ∧ T.unsized = false ∧ ∃ rp,
        (place (logic P) (decls P) (oracle P) S p).run g = .ok ((rp,T,.whole t),g') ∧
        S.canRead (logic P) rp :=
  checked _ _ _ _ _ _ _ _ _ _ (fun _ => Iff.rfl)

open Kernel in
-- spec: core.check.copy core.ctx.unsized core.check.hold
theorem whole_local (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name : String)
    {T : Ty} {a t} (found : S.lookup name = some ⟨T, a, .whole t⟩) :
    Operands.one (logic P) (decls P) (oracle P) S g (.copy (.loc name)) = .ok ((T,t,S),g) ↔
      isCopy P T = true ∧ T.unsized = false ∧ S.canRead (logic P) ⟨.loc name, []⟩ := by
  rw [kernel]
  simp only [true_and]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨rp, ok, read⟩
    rw [place, found] at ok
    cases ok
    exact read
  · intro read
    exact ⟨_, by rw [place, found]; rfl, read⟩

open Kernel in
-- spec: core.check.copy
theorem class_error (P : Program) (S : State KTm KTy) (g : Gen KTm KTy) (name : String)
    {T : Ty} {a t} (found : S.lookup name = some ⟨T, a, .whole t⟩) (missing : isCopy P T = false) :
    Operands.one (logic P) (decls P) (oracle P) S g (.copy (.loc name)) = .error "core.check.copy" := by
  rw [Read.copy_run, place, found]
  change Read.copyResult (logic P) (oracle P) S ((⟨.loc name, []⟩, T, .whole t), g) = _
  change (oracle P).copy T = false at missing
  simp [Read.copyResult, missing]

-- spec: core.check.copy core.syntax.places
theorem lookup_error {e : CoreError} (bad : (place K D O S p).run g = .error e) :
    Operands.one K D O S g (.copy p) = .error e.rule := by
  rw [Read.copy_run, bad]
  rfl

end Reference.Validity.Copy
