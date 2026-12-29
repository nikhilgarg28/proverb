import Reference.Validity.LinearHome

/-! The ghost inventory of all homes, in arbitrary enumeration order.
The archive is proof history. Neither list becomes a runtime flag.
This projection is a conservation law, not a license to move between
arbitrary places. An actual move needs its own place premises. -/
namespace Reference.Validity.HomeHistory
open LinearHome

-- spec: core.ghost.linear
structure Book where
  active : List Token
  used : List Token

-- spec: core.ghost.linear
def inventory (w : Book) := w.active ++ w.used

-- spec: core.ghost.linear
def Valid (w : Book) := (inventory w).Nodup

-- spec: core.ghost.linear core.check.destruct
inductive Change : Book → Book → Prop where
  | rearrange : xs.Perm ys → Change ⟨xs,done⟩ ⟨ys,done⟩
  | finish (parent : Parent) : Change ⟨tickets parent ++ rest,done⟩ ⟨rest,tickets parent ++ done⟩
  | issue {id : Nat} : Token.duty kind id ∉ live ++ done →
      Change ⟨live,done⟩ ⟨.duty kind id :: live,done⟩

-- spec: core.ghost.linear core.check.destruct
theorem unique {w v : Book} (step : Change w v) (ok : Valid w) : Valid v := by
  cases step with
  | rearrange perm => exact (perm.append_right _).nodup_iff.mp ok
  | @finish tail past parent =>
    have perm := (List.perm_append_comm (l₁ := tickets parent) (l₂ := tail)).append_right past
    simpa only [Valid,inventory,List.append_assoc] using perm.nodup_iff.mp ok
  | issue fresh => exact List.nodup_cons.mpr ⟨fresh,ok⟩

-- spec: core.ghost.linear types.zero-size
theorem history {w v : Book} (steps : Steps Change w v) (ok : Valid w) :
    Valid v ∧ v.active.Nodup ∧ (∀ t ∈ v.used, t ∉ v.active) := by
  have final : Valid v := by
    induction steps with
    | refl => exact ok
    | next s _ ih => exact ih (unique s ok)
  have distinct := List.pairwise_append.mp final
  exact ⟨final,distinct.1,fun _ past live => distinct.2.2 _ live _ past rfl⟩

-- spec: core.ghost.linear types.zero-size
theorem permission {w v : Book} (steps : Steps Change w v) (id : Nat) :
    Token.permission id ∈ v.active ↔ Token.permission id ∈ w.active := by
  induction steps with
  | refl => rfl
  | next s _ ih =>
    rw [ih]
    cases s with
    | rearrange perm => exact perm.mem_iff.symm
    | finish parent => cases parent <;> simp [tickets]
    | issue => simp

-- spec: core.ghost.linear
theorem accounted {w v : Book} (steps : Steps Change w v) (token : Token)
    (initial : token ∈ inventory w) : token ∈ inventory v := by
  induction steps with
  | refl => exact initial
  | next s _ ih =>
    apply ih
    cases s with
    | rearrange perm => exact (perm.append_right _).mem_iff.mp initial
    | finish =>
      simp only [inventory,List.mem_append] at initial ⊢
      rcases initial with (h|h)|h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    | issue => exact .tail _ initial

variable {F : Type} (rest done : List Token)

-- spec: core.ghost.linear types.zero-size
theorem sent (p : Place F) (out : Place F × Bundle F) (ok : move p = .ok out) :
    Change ⟨held p ++ rest,done⟩
      ⟨held out.1 ++ held (.whole out.2) ++ rest,done⟩ := by
  obtain ⟨same,gone,_⟩ := once _ _ ok
  rw [same,gone,List.nil_append]
  exact .rearrange (.refl _)

-- spec: core.ghost.linear core.check.destruct types.zero-size
theorem consumed (a : Access) (v : Bundle F) (out : Place F)
    (ok : destruct a (.whole v) = .ok out) :
    Change ⟨held (.whole v) ++ rest,done⟩ ⟨held out ++ rest,tickets v.parent ++ done⟩ := by
  rw [(retains v a out ok).2.2.2,List.append_assoc]
  exact .finish _

-- spec: core.ghost.linear core.check.destruct
theorem reissued (a : Access) (v : Bundle F) (out : Place F)
    (ok : destruct a (.whole v) = .ok out) (k : Kind) (id : Nat)
    (fresh : Token.duty k id ∉ (held out ++ rest) ++ (tickets v.parent ++ done)) :
    let rebuilt := reassemble (some (k,id)) v.fields
    Steps Change ⟨held (.whole v) ++ rest,done⟩
      ⟨held rebuilt ++ rest,tickets v.parent ++ done⟩ := by
  dsimp only
  rw [restored a v out ok k id,List.cons_append]
  exact .next (consumed rest done a v out ok) (.next (.issue fresh) .refl)

-- spec: core.ghost.linear core.check.destruct
theorem new_parent (a : Access) (v : Bundle F) (out : Place F)
    (ok : destruct a (.whole v) = .ok out) (k : Kind) (id : Nat)
    (initial : Valid ⟨held (.whole v) ++ rest,done⟩)
    (fresh : Token.duty k id ∉ (held out ++ rest) ++ (tickets v.parent ++ done)) :
    let rebuilt := reassemble (some (k,id)) v.fields
    (held rebuilt ++ rest).Nodup ∧ ∀ t ∈ tickets v.parent, t ∉ held rebuilt ++ rest := by
  have inv := history (reissued rest done a v out ok k id fresh) initial
  exact ⟨inv.2.1,fun t h => inv.2.2 t (List.mem_append_left _ h)⟩

end Reference.Validity.HomeHistory
