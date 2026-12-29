import Reference.Validity.ReplaceCore

/-! Only the three premise judgments for this input must agree.
No premise assumes that replacement itself is admitted, that its
target was initially whole, or that a global checker exists. -/
namespace Reference.Validity.ReplaceAgreement
open Proverb.CoreSpec ReplaceFlow ReplaceCore

variable {Tm LT : Type} [DecidableEq Tm] (K : Logic Tm LT)
  (D : Decls Tm LT) (r : Readers Tm LT) (i : Input Tm LT)

-- spec: core.check.replace
structure Premises : Prop where
  operand : ∀ a, (r.operand i.start).valid i.arg a ↔
    OperandOk K D i.start i.arg a.type a.value a.after
  place : ∀ a, (r.operand i.start).valid i.arg a → ∀ b,
    (r.place a.after).valid i.dest b ↔ PlaceOk K D a.after i.dest b.address b.type b.content
  conversion : ∀ a, (r.operand i.start).valid i.arg a → ∀ b,
    (r.place a.after).valid i.dest b →
    (r.convert a.after a.type b.type = true ↔ K.convTy a.after.logic [] a.type b.type)

-- spec: core.check.replace
theorem agreement (O : Oracle Tm LT) (h : Premises K D r i) (o : Output Tm LT) :
    Valid (effects K D O) r i o ↔ RValOk K D i.start (.replace i.dest i.arg) o.type o.old o.after := by
  constructor
  · rintro ⟨a,b,arg,dst,⟨whole,size,data,acc,conv⟩,write,ty⟩
    rw [ty]
    have place := (h.place a arg b).mp dst
    rw [whole] at place
    exact .replace ((h.operand a).mp arg) place size data acc
      ((h.conversion a arg b dst).mp conv) write
  · rcases o with ⟨T,x,s⟩
    intro ok
    cases ok with
    | @replace _ mid _ _ addr _ _ U v _ arg place size data acc conv write =>
      let a : ReplaceGate.Source Tm LT := ⟨U,v,mid⟩
      let b : ReplaceGate.Target Tm LT := ⟨addr,T,.whole x⟩
      have arg' := (h.operand a).mpr arg
      have place' := (h.place a arg' b).mpr place
      exact ⟨a,b,arg',place',⟨rfl,size,data,acc,(h.conversion a arg' b place').mpr conv⟩,
        write,rfl⟩

-- spec: core.check.replace
theorem checked (O : Oracle Tm LT) (ctx : Write.Context D O)
    (h : Premises K D r i) (o : Output Tm LT) :
    run (effects K D O) r i = .ok o ↔
      RValOk K D i.start (.replace i.dest i.arg) o.type o.old o.after :=
  (ran (effects K D O) r (exactWrite K D O ctx) i o).trans (agreement K D r i O h o)

-- spec: core.check.replace
theorem functional (O : Oracle Tm LT) (ctx : Write.Context D O)
    (h : Premises K D r i) {a b : Output Tm LT}
    (x : RValOk K D i.start (.replace i.dest i.arg) a.type a.old a.after)
    (y : RValOk K D i.start (.replace i.dest i.arg) b.type b.old b.after) : a = b :=
  Except.ok.inj (((checked K D r i O ctx h a).mpr x).symm.trans
    ((checked K D r i O ctx h b).mpr y))

end Reference.Validity.ReplaceAgreement
