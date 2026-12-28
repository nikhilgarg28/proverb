import Reference.Validity.MergedSide

/-! Re-enter a tuple side with the entire group of requests. Projection
paths are resolved to stable place IDs. At each boundary the result
retains every request in order and checks for reuse across entries. -/
namespace Reference.Validity.MergedLookup
open BorrowParts BorrowSearch BorrowSource BorrowSequence MergedSide

-- spec: perm.merged
inductive Emits (c : Frame) (ts : List Ticket) : Ticket → Binding → Prop where
  | outside : Emits c ts (n,.outside p) ⟨n,p⟩
  | inside : Chosen c ts m n a → BorrowCall.Read m n a x →
      Emits c ts (n,.inside m) ⟨n,BorrowReserve.place x.2⟩

-- spec: perm.merged
def emit (c : Frame) (ts : List Ticket) : Ticket → Except Unit Binding
  | (n,.outside p) => .ok ⟨n,p⟩
  | (n,.inside m) => do
    let a ← choose c ts m n
    let x ← BorrowCall.read m n a
    return ⟨n,BorrowReserve.place x.2⟩

-- spec: perm.merged
theorem emitted (c : Frame) (ts : List Ticket) (t : Ticket) (b : Binding) :
    emit c ts t = .ok b ↔ Emits c ts t b := by
  constructor
  · rcases t with ⟨n,_|m⟩
    · intro e; cases e; exact .outside
    · rw [emit]
      cases h : choose c ts m n with
      | error => intro e; cases e
      | ok a =>
        simp only [bind,Except.bind]
        cases r : BorrowCall.read m n a <;> intro e <;> cases e
        exact .inside ((chosen ..).mp h) ((BorrowCall.reads ..).mp r)
  · intro h; cases h with
    | outside => rfl
    | inside ok found =>
      simp [emit,(chosen ..).mpr ok,(BorrowCall.reads ..).mpr found,bind,Except.bind,pure,Except.pure]

-- spec: perm.merged
theorem blocked (c : Frame) (ts : List Ticket) (m : Nat) (n : Need)
    (mem : (n,Origin.inside m) ∈ ts) :
    emit c ts (n,.inside m) = .error () ↔
      ∀ side ∈ sides c m,
        ¬ ∃ bs, side.solve.valid (BorrowGroup.bundle (BorrowGroup.demands ts m) n) bs := by
  rw [← failed]
  change _ ↔ choose c ts m n = .error ()
  cases h : choose c ts m n with
  | error => simp [emit,h,bind,Except.bind]
  | ok a =>
    obtain ⟨b,inList,eq⟩ := found_request ((chosen ..).mp h) mem
    have someValue : ∃ x, BorrowCall.read m n a = .ok x := by
      rw [BorrowCall.read]
      cases e : a.2.find? (fun y => decide (y.need = n)) with
      | some => exact ⟨_,rfl⟩
      | none => exact False.elim ((List.find?_eq_none.mp e) b inList (decide_eq_true eq))
    obtain ⟨x,yes⟩ := someValue
    rw [(emitted ..).mpr (.inside ((chosen ..).mp h) ((BorrowCall.reads ..).mp yes))]
    simp

-- spec: perm.merged
def coherent : List Binding → Bool
  | [] => true
  | x :: xs => xs.all (fun y => allow y x) && coherent xs

-- spec: perm.merged
theorem compatible (bs : List Binding) :
    coherent bs = true ↔ bs.Pairwise (fun x y => Compatible y x) := by
  induction bs with
  | nil => exact iff_of_true rfl .nil
  | cons b bs ih => rw [coherent,Bool.and_eq_true,List.all_eq_true,ih,List.pairwise_cons]
                    simp only [allowed]

-- spec: perm.merged
def Valid (c : Frame) (ns : List Need) (bs : List Binding) :=
  ∃ ts slots, Scans c.ordinary [] ns slots ∧ Align (Route (source c)) slots ts ∧
    Align (Emits c ts) ts bs ∧ bs.Pairwise (fun x y => Compatible y x)

-- spec: perm.merged
def solve (c : Frame) (ns : List Need) : Except Unit (List Binding) :=
  match (pipeline (source c)).check ns with
  | .error _ => .error ()
  | .ok ts =>
    match ts.mapM (emit c ts) with
    | .error _ => .error ()
    | .ok bs => if coherent bs then .ok bs else .error ()

-- spec: perm.merged
theorem solved (c : Frame) (ns : List Need) (bs : List Binding) :
    solve c ns = .ok bs ↔ Valid c ns bs := by
  constructor
  · rw [solve]
    cases h : (pipeline (source c)).check ns with
    | error => intro e; cases e
    | ok ts =>
      obtain ⟨slots,scan,r⟩ := (selected ..).mp h
      simp only
      cases e : ts.mapM (emit c ts) with
      | error => intro u; cases u
      | ok ys =>
        simp only
        split
        · intro u; cases u
          exact ⟨ts,slots,scan,r,(aligned (emitted c ts) ..).mp e,(compatible _).mp (by assumption)⟩
        · intro u; cases u
  · rintro ⟨ts,slots,scan,r,es,ok⟩
    rw [solve,(selected (source c) ns ts).mpr ⟨slots,scan,r⟩]
    simp [(aligned (emitted c ts) ts bs).mpr es,(compatible _).mpr ok]

-- spec: perm.merged
def stage (c : Frame) := Stage.ofDecision (solve c) (Valid c) (solved c)

-- spec: perm.merged
theorem in_order (ok : Valid c ns bs) : bs.map Binding.need = ns := by
  obtain ⟨ts,slots,scan,r,es,_⟩ := ok
  rw [← order ((selected (source c) ns ts).mpr ⟨slots,scan,r⟩)]
  symm
  apply preserves _ es
  intro _ _ step; cases step <;> rfl

-- spec: perm.merged
theorem safe (ok : Valid c ns bs) : bs.Pairwise (fun x y => Compatible y x) := by
  obtain ⟨_,_,_,_,_,h⟩ := ok
  exact h

-- spec: perm.merged
def close (c : Frame) : Side :=
  ⟨c.ordinary :: c.owners.flatten.flatMap Side.visible,stage c,
    fun h => in_order h,fun h => safe h⟩

-- spec: perm.merged
theorem visibility (c : Frame) (n : Need) :
    (∃ s ∈ (close c).visible, Offers s n) ↔ Offers c.ordinary n ∨
      ∃ ss ∈ c.owners, ∃ side ∈ ss, ∃ s ∈ side.visible, Offers s n := by
  constructor
  · rintro ⟨s,m,h⟩
    rcases List.mem_cons.mp m with rfl | later
    · exact .inl h
    · obtain ⟨side,inList,vis⟩ := List.mem_flatMap.mp later
      obtain ⟨ss,m₁,m₂⟩ := List.mem_flatten.mp inList
      exact .inr ⟨ss,m₁,side,m₂,s,vis,h⟩
  · rintro (h|⟨ss,m₁,side,m₂,s,vis,h⟩)
    · exact ⟨_,List.mem_cons_self,h⟩
    · exact ⟨s,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨side,List.mem_flatten.mpr ⟨ss,m₁,m₂⟩,vis⟩),h⟩

-- spec: perm.merged
def slots (addr : Nat → Nat) (xs : List Binding) : List MergedRuntime.Slot :=
  xs.map (fun x => (addr x.place,x.need.key))

-- spec: perm.merged
theorem runtime (hit : solve c (requests i k t) = .ok bs) (addr : Nat → Nat) :
    (slots addr bs).map Prod.snd = PermissionParts.parts t := by
  rw [← (one_entry i k t).1,← in_order ((solved ..).mp hit),slots,List.map_map,List.map_map]; rfl

end Reference.Validity.MergedLookup
