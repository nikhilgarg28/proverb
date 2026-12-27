import Reference.Validity.ProjectionBinding

/-! The function-body checker and the by-value read of a free associated
member use the same bound environment. -/
namespace Reference.Validity.ProjectionRead
open Proverb.CoreSpec Proverb.CoreSpec.Kernel
open ProjectionBinding (available)

/-- Other binders opened in a function body cannot contribute bounds for
this receiver. This uses the same trait table for both scope closures. -/
-- spec: gen.assoc.copy core.ty.assoc
theorem scope (P : Program) (ps added : List Kernel.TyParam) (name : String)
    (fresh : ∀ p ∈ added, p.name ≠ name) :
    available {P with scope := ps ++ added} name = available {P with scope := ps} name := by
  have none : added.filter (·.name == name) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p mem
    simp [fresh p mem]
  let Q := {P with scope := ps ++ added}
  let R := {P with scope := ps}
  have closures : Q.closureAt (.param name) = R.closureAt (.param name) := by
    funext b
    exact ProjectionBinding.closure_traits Q R rfl _ b
  unfold available
  change ((ps ++ added).filter (·.name == name)).flatMap _ = _
  rw [List.filter_append, none, List.append_nil]
  change ((ps.filter (·.name == name)).flatMap fun q => q.bounds.flatMap (Q.closureAt (.param name))) = _
  rw [closures]

/-- The complete result on an initialized, readable whole local of a free
member type. A marked member returns its existing contents and preserves
the full state and generator. An unmarked member produces the copy error. -/
-- spec: gen.assoc.copy core.ty.assoc core.check.copy core.check.hold
theorem operand (P : Program) (S : State KTm KTy) (g : Gen KTm KTy)
    (localName name trait member : String) (args : List Ty) (indices : List KTm)
    (evidence : List Kernel.Ev) (tr : TraitDecl)
    (decl : P.traits.find? (·.name == trait) = some tr)
    (free : ∀ b ∈ available P name, b.bindings.lookup member = none)
    (a : Proverb.CoreSpec.Access) (t : KTm) :
    let raw : Ty := .assoc trait member (.param name :: args) indices evidence
    S.lookup localName = some ⟨raw, a, .whole t⟩ →
    S.canRead (logic P) ⟨.loc localName, []⟩ →
    Operands.one (logic P) (decls P) (oracle P) S g (.copy (.loc localName)) =
      if member ∈ tr.copyAssocs then .ok ((raw, t, S), g) else .error "core.check.copy" := by
  intro raw found read
  have absence : ¬∃ v, ProjectionBinding.Established P
      [.assoc trait member (.param name :: args.map (normTy P)) indices evidence]
      name trait member (args.map (normTy P)) v := by
    rintro ⟨_, b, m, hit⟩
    have bind := hit.2.2
    rw [free b m] at bind
    cases bind
  have copy := (ProjectionBinding.abstract_classes P name trait member args indices evidence tr decl absence).1
  split
  · rename_i yes
    exact (Copy.whole_local P S g localName found).mpr ⟨copy.mpr yes, rfl, read⟩
  · rename_i no
    exact Copy.class_error P S g localName found (Bool.eq_false_iff.mpr fun h => no (copy.mp h))

/-- A caller's initial scope is replaced by the function's own parameters.
If the body's opened names are fresh for the receiver, the signature alone
must supply the free-member premise. The local read uses precisely the
environment passed to the actual function checker. -/
-- spec: gen.assoc.copy core.ty.assoc core.check.copy
theorem function_body (P : Program) (sig : FnSig KTm KTy) (body : Stmt KTm KTy)
    (name trait member : String) (tr : TraitDecl)
    (decl : P.traits.find? (·.name == trait) = some tr)
    (fresh : ∀ p ∈ body.openedScope (logic P), p.name ≠ name)
    (free : ∀ b ∈ available {P with scope := sig.typeParams} name, b.bindings.lookup member = none) :
    ∃ Q, Kernel.checkFn P sig body = Proverb.CoreSpec.checkFn (logic Q) (decls Q) (oracle Q) sig body ∧
      ∀ (S : State KTm KTy) (g : Gen KTm KTy) (localName : String) (args : List Ty) (indices : List KTm)
        (evidence : List Kernel.Ev) (a : Proverb.CoreSpec.Access) (t : KTm),
        let raw : Ty := .assoc trait member (.param name :: args) indices evidence
        S.lookup localName = some ⟨raw, a, .whole t⟩ → S.canRead (logic Q) ⟨.loc localName, []⟩ →
        Operands.one (logic Q) (decls Q) (oracle Q) S g (.copy (.loc localName)) =
          if member ∈ tr.copyAssocs then .ok ((raw, t, S), g) else .error "core.check.copy" := by
  let Q := {P with scope := sig.typeParams ++ body.openedScope (logic P)}
  refine ⟨Q, rfl, fun S g localName args indices evidence a t => ?_⟩
  apply operand Q S g localName name trait member args indices evidence tr decl _ a t
  intro b mem
  exact free b ((scope P sig.typeParams _ name fresh) ▸ mem)

end Reference.Validity.ProjectionRead
