import Reference.Validity.YieldOrigin

/-! Follow any dependency down to a root, without relying on
the particular root a callee ultimately selects. Separately,
exhibit an exclusive path all the way to its source. -/
namespace Reference.Validity.YieldTrace
open YieldBase YieldOrigin

-- spec: fn.accessor.origin core.check.accessor-def
inductive Depends (r : Root) : Expr → Prop where
  | here : Depends r (.direct r)
  | part : Depends r e → Depends r (.part e t)
  | alias : Depends r e → Depends r (.alias a e)
  | argument : p ∈ xs → Depends r p.2 → Depends r (.call a xs)

-- spec: fn.accessor.origin core.check.accessor-def
inductive Mutable (r : Root) : Expr → Prop where
  | here : Supports r .exclusive → Mutable r (.direct r)
  | part : Mutable r e → Mutable r (.part e t)
  | alias : Mutable r e → Mutable r (.alias .exclusive e)
  | argument : (Loan.exclusive,e) ∈ xs → Mutable r e → Mutable r (.call .exclusive xs)

-- spec: fn.accessor.origin core.check.accessor-def
theorem every (d : Depends r e) (ok : Rooted e m) : ∃ a, Supports r a := by
  induction d generalizing m with
  | here => cases ok with | direct h => exact ⟨_,h⟩
  | part _ ih => cases ok with | part h => exact ih h
  | alias _ ih => cases ok with | alias _ h => exact ih h
  | argument mem _ ih => cases ok with | call _ _ h => exact ih (h _ mem)

-- spec: fn.accessor.origin core.check.accessor-def
theorem forbidden (d : Depends r e) (bad : base r = none) :
    (stage m).check e = .error () := by
  apply (rejected ..).mpr
  intro h
  obtain ⟨_,a⟩ := every d h
  obtain ⟨_,eq,_⟩ := (supports ..).mpr a
  rw [bad] at eq
  cases eq

-- spec: fn.accessor.origin core.check.accessor-def
theorem no_local (d : Depends (.local i) e) : (stage m).check e = .error () :=
  forbidden d rfl

-- spec: fn.accessor.origin core.check.accessor-def
theorem no_value (d : Depends (.parameter i .take) e) : (stage m).check e = .error () :=
  forbidden d rfl

-- spec: fn.accessor.origin core.check.accessor-def
theorem no_owned (d : Depends (.storage i .owned a) e) : (stage m).check e = .error () :=
  forbidden d rfl

-- spec: fn.accessor.origin core.check.accessor-def
theorem traced (h : Rooted e m) (exclusive : m = .exclusive) :
    ∃ r, Mutable r e := by
  induction h with
  | direct s => cases exclusive; exact ⟨_,.here s⟩
  | part _ ih =>
    obtain ⟨_,b⟩ := ih exclusive
    exact ⟨_,.part b⟩
  | alias p _ ih =>
    cases exclusive
    rcases p with bad|rfl
    · cases bad
    obtain ⟨_,b⟩ := ih rfl
    exact ⟨_,.alias b⟩
  | call p b _ ih =>
    cases exclusive
    rcases p with bad|rfl
    · cases bad
    rcases b with bad | ⟨⟨a,t⟩,mem,eq⟩
    · cases bad
    change a = .exclusive at eq
    cases eq
    obtain ⟨_,d⟩ := ih _ mem rfl
    exact ⟨_,.argument mem d⟩

-- spec: fn.accessor.origin core.check.accessor-def
theorem authority (p : Mutable r e) : Depends r e ∧ base r = some .exclusive := by
  induction p with
  | here h => exact ⟨.here,exclusive h⟩
  | part _ ih => exact ⟨.part ih.1,ih.2⟩
  | alias _ ih => exact ⟨.alias ih.1,ih.2⟩
  | argument m _ ih => exact ⟨.argument m ih.1,ih.2⟩

-- spec: fn.accessor.origin core.check.accessor-def values.alias.result core.check.accessor.pass
theorem transferred (h : (stage .exclusive).check e = .ok t) :
    t = e ∧ ∃ r, Mutable r t ∧ base r = some .exclusive := by
  obtain ⟨ok,rfl⟩ := (Stage.accepts ..).mp h
  obtain ⟨r,d⟩ := traced ok rfl
  exact ⟨rfl,r,d,(authority d).2⟩

-- spec: fn.accessor.origin core.check.accessor-def values.alias.result
theorem alias (a m : Loan) (e : Expr) :
    (stage m).check (.alias a e) = .ok (.alias a e) ↔
      Provides a m ∧ (stage a).check e = .ok e := by
  rw [Stage.accepts,Stage.accepts]
  constructor
  · rintro ⟨h,_⟩
    cases h with | alias p r => exact ⟨p,r,rfl⟩
  · rintro ⟨p,h,_⟩; exact ⟨.alias p h,rfl⟩

end Reference.Validity.YieldTrace
