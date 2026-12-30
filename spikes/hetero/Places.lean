import Ledger
open Proverb.Machine Proverb.Machine.Charter Classical
namespace Twin
noncomputable section
abbrev openCell (t : Type) (a : Loc) (s : Option Value) :=
  edit (cellS (Vs := vs) t a PFrac.one s)

theorem unpackBooks {t : Type} {a : Loc} {s : Option Value} {v : View vs} {r : Stake}
    (h : books v (join (openCell t a s) r)) :
    hbooks v (join (cellS (Vs := vs) t a PFrac.one s) (total r)) := by
  unfold books openCell at h
  rwa [total_join,total_edit] at h

theorem packBooks {t : Type} {a : Loc} {s : Option Value} {v : View vs} {r : Stake}
    (h : hbooks v (join (cellS (Vs := vs) t a PFrac.one s) (total r))) :
    books v (join (openCell t a s) r) := by
  unfold books openCell
  rwa [total_join,total_edit]

-- Adapt HeapOps' physical replacement proof to the editing ledger.
def place (t : Type) (a : Loc) : PlaceMutImpl machine 1 t a Value where
  stakes s := issued (openCell t a (some s))
  ready _ := True
  value s _ := s
  load_ok x _ := by
    intro m rest _ hb
    unfold issued at hb
    obtain ⟨_,_,b,hv,_,hok⟩ := cell_at (unpackBooks hb)
    refine ⟨⟨b,hv⟩,?_⟩
    unfold observe
    rw [(view_some hv).1]
    exact hok
  Fr := Unit
  frame _ := ()
  frame_keeps s s' _ d hd := by
    unfold issued
    erw [Holding.single_ne _ (Ne.symm hd), Holding.single_ne _ (Ne.symm hd)]
  set _ v := v
  store_ok x v _ ht := by
    intro m rest hm hb
    unfold issued at hb ⊢
    have hb := unpackBooks hb
    obtain ⟨a0, a1, b, hv, hf, hok⟩ := cell_at hb
    obtain ⟨hl, tg⟩ := view_some hv
    -- every record of a Heap block is at the cell's location, so the
    -- store hits no other
    have hroom : room (S := machine) m t a := by
      intro b' hb' r hr _ hi
      rw [hl] at hb'; cases hb'
      obtain ⟨r0, r1⟩ := hb.2.1 _ b hv r hr
      simp [Block.isAt, r0, r1, a0, a1] at hi
    refine ⟨⟨b, hv⟩, ⟨x, by unfold observe; rw [hl]; exact hok⟩, hroom, fun old m2 r => ?_⟩
    obtain ⟨m1, s1, s2⟩ := r
    cases s1 with
    | take _ _ _ b' hl' _ =>
      rw [hl] at hl'; cases hl'
      cases s2 with
      | store _ _ _ b1 _ hl1 hf1 _ =>
        have e1 : b1 = { b with recs := b.unrec a.addr.off a.cell } := by
          have := Mem.live_some hl1
          simp [Mem.set_blocks] at this
          exact this.1.symm
        subst e1
        have lv := (Mem.live_some hl).2
        apply packBooks
        rw [Mem.set_set, view_set hl ?lv ?tg, ite_eq_left tg]
        case lv => exact lv
        case tg => rfl
        refine cell_update hb hv rfl rfl ?_ ?_
        · intro r hr
          rcases List.mem_cons.mp hr with e | e
          · subst e; exact ⟨a0, a1⟩
          · exact recs_unrec hb hv _ _ r (List.mem_filter.mp e).1
        · exact observe_store hf1 ht rfl rfl rfl rfl
  set_ready _ _ := trivial
  set_value _ _ := rfl
  set_frame _ _ := rfl

theorem initCell (t : Type) (a : Loc) (v : Value) (ht : vs.hasTy v t) :
    Triple machine 1 (openCell t a none) (.store t a v)
      (fun _ => openCell t a (some v)) := by
  intro m rest hm hb
  have hb := unpackBooks hb
  obtain ⟨a0, a1, b, hv, hf, hok⟩ := cell_at hb
  obtain ⟨hl, tg⟩ := view_some hv
  -- the cell is empty and every record of a Heap block is at its location,
  -- so the store hits nothing
  have hcl : b.clearable a (vs.size t) 1 := by
    intro r hr _
    exfalso
    obtain ⟨r0, r1⟩ := hb.2.1 _ b hv r hr
    have := List.find?_eq_none.mp hok r hr
    simp [Block.isAt, r0, r1, a0, a1] at this
  refine ⟨fun hfault => hfault ⟨_, _, Step.store m t a v b ht hl (fits_at a0 hf) hcl⟩,
    fun r m' s => ?_⟩
  cases s with
  | store _ _ _ b' _ hl' hf' _ =>
    rw [hl] at hl'; cases hl'
    have lv := (Mem.live_some hl).2
    refine ⟨fun d hd => ?_, ?_⟩
    · rw [view_set hl ?lv ?tg, ite_eq_right (by rw [tg]; exact Ne.symm hd)]
      case lv => exact lv
      case tg => rfl
    apply packBooks
    rw [view_set hl ?lv2 ?tg2, ite_eq_left tg]
    case lv2 => exact lv
    case tg2 => rfl
    refine cell_update hb hv rfl rfl ?_ (observe_store hf' ht rfl rfl rfl rfl)
    intro r hr
    rcases List.mem_cons.mp hr with e | e
    · subst e; exact ⟨a0, a1⟩
    · exact hb.2.1 _ b hv r (List.mem_filter.mp e).1

end
end Twin
