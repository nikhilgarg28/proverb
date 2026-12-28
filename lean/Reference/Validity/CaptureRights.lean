import Reference.Validity.CaptureAcquire

/-! The restriction a capture adds to the *outer* scope. Releasing
a loan removes that restriction. It never resurrects a moved place.
The place judgment supplies paths for resolved provider identities,
so even a different projection can conflict with the capture. -/
namespace Reference.Validity.CaptureRights
open CaptureAcquire CaptureParts MergedPlace
open BorrowSearch (Binding)
open UnitOperand (Borrow)
open PermissionPlan (Mode)

-- spec: fn.capture.by-type
inductive Effect where
  | copied | moved | held (kind : Borrow)

-- spec: fn.capture.by-type
def named (copy : Bool) : Mode → Effect
  | .read => .held .shared
  | .write => .held .exclusive
  | .take => if copy then .copied else .moved

-- spec: fn.capture.by-type
def effect (s : Saved) (b : Binding) : Effect :=
  if owning s.entries b.need then
    match b.need.kind with
    | .shared => .copied
    | .exclusive => .moved
  else .held b.need.kind

-- spec: fn.capture.by-type perm.tuple.parts
theorem as_named (ok : Valid w qs s) (pos : s.entries[i]? = some q)
    (source : b ∈ sources s i) :
    effect s b = named (w.copy b.need.key) q.mode := by
  have eq : b.need.entry = i := of_decide_eq_true (List.mem_filter.mp source).2
  have h : b.need ∈ parts w i q := by
    rw [← complete ok pos]; exact List.mem_map_of_mem source
  simp only [effect,owning,eq,pos,Option.map_some]
  rw [parts] at h
  cases m : q.mode <;> rw [m] at h
  · rw [((BorrowParts.one_entry i .shared q.type).2 _ h).2]; rfl
  · rw [((BorrowParts.one_entry i .exclusive q.type).2 _ h).2]; rfl
  · obtain ⟨n,_,e⟩ := List.mem_map.mp h
    generalize b.need = x at e ⊢
    subst x
    cases w.copy n.key <;> rfl

-- spec: fn.capture.by-type
def allows (live : Bool) (k : Borrow) (p q : Path) : Effect → Bool
  | .copied => true
  | .moved => separate p q
  | .held h => !live || (decide (k = .shared) && decide (h = .shared)) || separate p q

-- spec: fn.capture.by-type
def Allows (live : Bool) (k : Borrow) (p q : Path) : Effect → Prop
  | .copied => True
  | .moved => DisjointPaths p q
  | .held h => (live = false ∨ (k = .shared ∧ h = .shared)) ∨ DisjointPaths p q

-- spec: fn.capture.by-type
theorem allowed (live : Bool) (k : Borrow) (p q : Path) (a : Effect) :
    allows live k p q a = true ↔ Allows live k p q a := by
  cases a <;> simp only [allows,Allows,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,separated,iff_self]

-- spec: fn.capture.by-type
abbrev Paths := Nat → Path

-- spec: fn.capture.by-type
def free (paths : Paths) (s : Saved) (live : Bool) (k : Borrow) (p : Path) :=
  s.providers.all fun b => allows live k p (paths b.place) (effect s b)

-- spec: fn.capture.by-type
theorem clear (paths : Paths) (s : Saved) (live : Bool) (k : Borrow) (p : Path) :
    free paths s live k p = true ↔
      ∀ b ∈ s.providers, Allows live k p (paths b.place) (effect s b) := by
  simp only [free,List.all_eq_true,allowed]

-- spec: fn.capture.by-type
theorem held (m : b ∈ s.providers) (h : effect s b = .held mode)
    (g : free paths s true k p = true) (over : ¬DisjointPaths p (paths b.place)) :
    k = .shared ∧ mode = .shared := by
  have a := (clear ..).mp g b m
  rw [h,Allows] at a
  exact (a.resolve_right over).resolve_left (by decide)

-- spec: fn.capture.by-type
theorem released (paths : Paths) (s : Saved) (k : Borrow) (p : Path) :
    free paths s false k p = true ↔
      ∀ b ∈ s.providers, effect s b = .moved → DisjointPaths p (paths b.place) := by
  rw [clear]
  constructor
  · intro h b m moved
    have a := h b m; rw [moved] at a; exact a
  · intro h b m
    cases e : effect s b with
    | moved => exact h b m e
    | copied => exact trivial
    | held => exact .inl (.inl rfl)

-- spec: fn.capture.by-type fn.contract.find.choice
def protect (paths : Paths) (s : Saved) (live : Bool) (e : MergedScope.Env) : MergedScope.Env :=
  { e with allowed := fun k p => e.allowed k p && free paths s live k p }

-- spec: fn.capture.by-type fn.contract.find.choice
theorem available (paths : Paths) (s : Saved) (live : Bool) (e : MergedScope.Env)
    (k : Borrow) (x : MergedScope.Held) :
    MergedScope.available (protect paths s live e) k x = true ↔
      MergedScope.available e k x = true ∧ free paths s live k x.path = true := by
  simp only [MergedScope.eligibility,protect,Bool.and_eq_true]
  exact ⟨fun ⟨a,⟨b,c⟩,d⟩ => ⟨⟨a,b,d⟩,c⟩,fun ⟨⟨a,b,d⟩,c⟩ => ⟨a,⟨b,c⟩,d⟩⟩

-- spec: fn.capture.by-type fn.capture.all
theorem exact_effect (ok : Valid w qs s) (m : b ∈ s.providers) :
    ∃ q, s.entries[b.need.entry]? = some q ∧
      effect s b = named (w.copy b.need.key) q.mode := by
  obtain ⟨q,pos,mem⟩ := no_extra ok m
  exact ⟨q,pos,as_named ok pos mem⟩

end Reference.Validity.CaptureRights
