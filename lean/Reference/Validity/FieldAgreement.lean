import Reference.Validity.FieldRepack
import Reference.Validity.TupleProgram

/-! A construction that passed the ordered judgment already gives
the exact types recorded at opening. An unchanged declaration can
be closed without reproving a dependent field. A changed index must
be accounted for even when the field is still initialized. -/
namespace Reference.Validity.FieldAgreement
open FieldFreeze FieldIndices FieldClose TupleValues TupleReads
open VersionRead (refs)

variable (p : Rules) (w : World)

-- spec: types.tuple.dependent values.open.dependent types.struct.dependent
theorem same_types (ok : TupleBuild.Together rules w [] xs args vs)
    {i : Nat} (atField : xs[i]? = some x) :
    ∃ v a, vs[i]? = some v ∧ args[i]? = some a ∧
      (freeze w (xs.zip vs))[i]? = some ⟨x,v,expected w vs x⟩ ∧
      TupleOperand.Accepts rules ⟨vs.take i,expected w vs x⟩ a v := by
  have length := (TupleBuild.sizes rules w ok).2.1
  have pos {pre : List Value} {ys as' zs}
      (b : TupleBuild.Builds rules w (fun _ => vs) pre ys as' zs) {j : Nat}
      (m : ys[j]? = some x) :
      ∃ v a, zs[j]? = some v ∧ as'[j]? = some a ∧
        TupleOperand.Accepts rules ⟨pre ++ zs.take j,expected w vs x⟩ a v := by
    induction b generalizing j with
    | nil => cases m
    | cons a _ ih =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at m
        cases m; rw [List.take_zero,List.append_nil]
        exact ⟨_,_,rfl,rfl,a⟩
      | succ j =>
        have h := ih m; simp only [List.append_assoc,List.singleton_append] at h
        exact h
  obtain ⟨v,a,pv,pa,h⟩ := pos (pre := []) ok atField
  refine ⟨_,_,pv,pa,?_,h⟩
  rw [freeze,List.getElem?_map,List.map_snd_zip (Nat.le_of_eq length)]
  rw [show (xs.zip vs)[i]? = some (x,v) from List.getElem?_zip_eq_some.mpr ⟨atField,pv⟩]
  rfl

-- spec: types.tuple.dependent values.open.dependent values.open.close
theorem from_source (ok : (TupleProgram.pipeline c arm).check g = .ok vs) (d : ScopeEnd.Duty) :
    ∃ xs, (TupleProgram.declare c).valid g xs ∧
      (FieldRepack.stage p arm.world).check ((freeze arm.world (xs.zip vs)).map (.whole d ·)) =
        .ok (xs.zip vs) ∧ (level (xs.zip vs) 0).fields = xs ∧
      current (freeze arm.world (xs.zip vs)) = vs := by
  obtain ⟨xs,h,b⟩ := (Stage.accepts ..).mp ok
  exact ⟨xs,h,FieldRepack.roundtrip ..,constructed arm.world b⟩

-- spec: types.tuple.dependent values.open.dependent
theorem retained {ys : List Cell} {i : Nat} (atField : ys[i]? = some x)
    (original : x.held = expected w snapshot x.field)
    (same : ∀ j, Use.mk (.slot j) false ∈ refs x.field.type →
      snapshot[j]?.map observed = (current ys)[j]?.map observed) :
    i ∉ report p w ys := by
  rw [precise]
  rintro ⟨y,h,ne⟩
  cases Option.some.inj (h.symm.trans atField)
  rw [original,(unchanged w _ _ _).mpr same] at ne
  exact ne (reflexive ..)

-- spec: values.open.dependent perm.index-eq
theorem obligation {ys : List Cell} {i k : Nat} (atField : ys[i]? = some x)
    (left : (p.shape x.held).indices[k]? = some a)
    (right : (p.shape (expected w (current ys) x.field)).indices[k]? = some b)
    (different : a ≠ b) (missing : ¬p.equality.valid (a,b) ()) :
    i ∈ report p w ys := by
  rw [precise]
  exact ⟨_,atField,fun ok => missing (necessary p ok left right different)⟩

-- spec: values.open.dependent perm.index-eq
theorem discharged {ys : List Cell} {i : Nat} (atField : ys[i]? = some x)
    (positions : holes (p.shape x.held) (p.shape (expected w (current ys) x.field)) = .ok zs)
    (proved : ∀ z ∈ zs, p.equality.valid z ()) : i ∉ report p w ys := by
  rw [precise]
  rintro ⟨_,h,n⟩
  cases Option.some.inj (h.symm.trans atField)
  exact n ⟨_,(generated ..).mp positions,proved⟩

end Reference.Validity.FieldAgreement
