import Reference.Validity.BundleLower
import Reference.Validity.BundleLive
import Reference.Validity.BundleFields
import Reference.Validity.RestBacking

/-! Relate the lexical plan to the actual reservation and observation checks. Ordinary mixed slots stay in the caller's environment on every path. Releasing an inner group leaves earlier reservations intact. -/
namespace Reference.Validity.BundleAgreement
open BundleExtent BundleExit BundleCall BundleLower RestAccess

variable {V : Type} (g : Group V) (u : Site) (ps : List YieldColumns.Piece)

-- spec: elab.accessor-extent values.alias.tuple
theorem aliases (bound : BundlePattern.Names g.key m n ps names)
    (a : YieldColumns.Columns ds ps view)
    (ok : (BundleLower.stage g u ps).check es = .ok out) :
    names.filterMap BundlePattern.placed = view.places.map (fun p => (g.key,m,p.2)) ∧
    names.filterMap BundlePattern.owned = out.values := by
  obtain ⟨aliases,values⟩ := BundlePattern.columns _ _ bound a
  exact ⟨aliases,values.trans ((YieldColumns.positions a).2.2.1.trans
    (owned_first _ _ _ ok).1.symm)⟩

-- spec: elab.accessor-extent values.alias.tuple
theorem no_early (a : u.aliasBlock = some b) (pre : List Event) (h : Stays (.block b) pre) :
    (BundleLower.stage g u ps).check pre =
      .ok ⟨prelude g.key ps ++ pre.map Op.event,ps.filterMap YieldColumns.own,.live g⟩ := by
  rw [Stage.accepts]
  refine ⟨⟨⟨pre,none,[]⟩,.pending⟩,_,?_,.live,?_⟩
  · rw [owner,a]; exact ⟨⟨h,rfl,rfl⟩,rfl⟩
  · simp [assemble,body,emitExit]

-- spec: elab.accessor-extent values.alias.tuple
theorem after_block (a : u.aliasBlock = some b) (pre tail : List Event)
    (h : Stays (.block b) pre) (done : Settles g .release (.ended xs env fs)) :
    (BundleLower.stage g u ps).check (pre ++ .endOf (.block b) :: tail) =
      .ok ⟨prelude g.key ps ++
        (pre.map Op.event ++ [.release g.key,.publish g.key,.event (.endOf (.block b))] ++
          tail.map Op.event),ps.filterMap YieldColumns.own,.ended xs env fs⟩ := by
  rw [Stage.accepts]
  refine ⟨⟨⟨pre,some (.endOf (.block b)),tail⟩,.release⟩,_,?_,done,rfl⟩
  rw [owner,a]; exact ⟨⟨h,rfl,rfl⟩,by simp [Ends,Needed]⟩

-- spec: elab.accessor-extent values.alias.tuple
theorem through_return (pre : List Event) (h : Stays (owner u) pre) (member : g.key ∈ ds) :
    (BundleLower.stage g u ps).check (pre ++ [.returning ds]) =
      .ok ⟨prelude g.key ps ++ (pre.map Op.event ++ [.pass g.key,.event (.returning ds)]),
        ps.filterMap YieldColumns.own,.passed g⟩ := by
  rw [Stage.accepts]
  refine ⟨⟨⟨pre,some (.returning ds),[]⟩,.transfer⟩,_,⟨⟨h,trivial,rfl⟩,member⟩,.passed,?_⟩
  simp [assemble,body,atEnd,emitExit]

-- spec: elab.accessor-extent values.alias.tuple
theorem complete (ok : (BundleLower.stage g u ps).check es = .ok out)
    (result : out.result = .ended xs env fs) :
    env = g.parent.earlier ∧ (∀ p ∈ g.parent.cut.parents, RestLaw.Restored p xs) ∧
    (∃ cs, RestNest.Returned g.children cs ∧
      RestFrame.receipts g.parent.cut.parts xs = g.endings cs) ∧
    fs = YieldPublish.emit (g.world xs) g.args .release g.facts := by
  have e := effect _ _ _ ok
  rw [result] at e
  obtain ⟨_,⟨_,children,done⟩,facts⟩ := group_only _ e
  exact ⟨done.2.2,done.2.1,⟨_,children,done.1.2.2.2⟩,facts⟩

-- spec: elab.accessor-extent values.alias.tuple
theorem original_memory {A : Type} (heap : RestBacking.Memory A)
    (p : RestFrame.Address) (l r : List A) (valid : n ≤ p.extent) (left : RestBacking.At heap (RestSlice.left p n) l)
    (right : RestBacking.At heap (RestSlice.right p n) r) (old : List A) :
    RestLaw.Restored (RestSlice.parent A p n) (RestSlice.parts p n l r) ∧
    RestBacking.At heap p (l ++ r) := by
  have h := (RestBacking.release heap p n old l r valid left right).2
  rw [RestSlice.contents] at h; exact h

end Reference.Validity.BundleAgreement
