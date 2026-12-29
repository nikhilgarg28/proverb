import Reference.Validity.TransportPlan

/-! Replacements of distinct arguments commute even when their terms,
or the values they denote, coincide. This concerns checked positions
and does not choose a position for an ambiguous source proof. -/
namespace Reference.Validity.TransportOrder
open TransportStep TransportPlan

variable {I V : Type} {a b c d : I} {xs ys zs : List I} {i j : Nat}

-- spec: logic.transport
theorem first :
    At a b 0 xs ys ↔ ∃ tail, xs = a :: tail ∧ ys = b :: tail := by
  constructor
  · rintro ⟨pre,post,len,rfl,rfl⟩
    obtain rfl := List.length_eq_zero_iff.mp len
    exact ⟨post,rfl,rfl⟩
  · rintro ⟨tail,rfl,rfl⟩
    exact ⟨[],tail,rfl,rfl,rfl⟩

-- spec: logic.transport
theorem later :
    At a b (i+1) xs ys ↔ ∃ h pre post,
      xs = h :: pre ∧ ys = h :: post ∧ At a b i pre post := by
  constructor
  · rintro ⟨pre,post,len,rfl,rfl⟩
    cases pre with
    | nil => contradiction
    | cons h tail => exact ⟨h,_,_,rfl,rfl,tail,post,Nat.succ.inj len,rfl,rfl⟩
  · rintro ⟨h,_,_,rfl,rfl,left,right,len,rfl,rfl⟩
    exact ⟨h::left,right,by simp [len],rfl,rfl⟩

-- spec: logic.transport
theorem commute (diff : i ≠ j) (left : At a b i xs ys) (right : At c d j ys zs) :
    ∃ mid, At c d j xs mid ∧ At a b i mid zs := by
  induction i generalizing j xs ys zs with
  | zero =>
    obtain ⟨tail,rfl,rfl⟩ := first.mp left
    cases j with
    | zero => exact (diff rfl).elim
    | succ j =>
      obtain ⟨h,pre,post,cons,rfl,step⟩ := later.mp right
      obtain ⟨rfl,rfl⟩ := List.cons.inj cons
      exact ⟨a::post,later.mpr ⟨a,tail,post,rfl,rfl,step⟩,first.mpr ⟨post,rfl,rfl⟩⟩
  | succ i ih =>
    obtain ⟨h,pre,post,rfl,rfl,step⟩ := later.mp left
    cases j with
    | zero =>
      obtain ⟨tail,cons,rfl⟩ := first.mp right
      obtain ⟨rfl,rfl⟩ := List.cons.inj cons
      exact ⟨d::pre,first.mpr ⟨pre,rfl,rfl⟩,later.mpr ⟨d,pre,post,rfl,rfl,step⟩⟩
    | succ j =>
      obtain ⟨k,before,after,cons,rfl,step'⟩ := later.mp right
      obtain ⟨rfl,rfl⟩ := List.cons.inj cons
      obtain ⟨mid,l,r⟩ := ih (fun same => diff (congrArg Nat.succ same)) step step'
      exact ⟨h::mid,later.mpr ⟨h,pre,mid,rfl,rfl,l⟩,later.mpr ⟨h,mid,after,rfl,rfl,r⟩⟩

variable {val : I → V} {qs rs : List (Request val)}

-- spec: logic.transport
theorem reorder (order : qs.Perm rs) (separate : (qs.map Request.pos).Nodup)
    (path : Via val qs xs ys) : Via val rs xs ys := by
  induction order generalizing xs with
  | nil => exact path
  | cons q _ ih =>
    cases path with
    | next step rest => exact .next step (ih (List.nodup_cons.mp separate).2 rest)
  | swap q r _ =>
    have neq : r.pos ≠ q.pos := fun same =>
      (List.nodup_cons.mp separate).1 (by simp [same])
    cases path with
    | next firstStep rest =>
      cases rest with
      | next secondStep suffix =>
        obtain ⟨p,a,b,u,l⟩ := firstStep
        obtain ⟨q,c,d,v,r⟩ := secondStep
        obtain ⟨mid,one,two⟩ := commute neq l r
        exact .next ⟨q,c,d,v,one⟩ (.next ⟨p,a,b,u,two⟩ suffix)
  | trans p _ ih jk =>
    exact jk ((p.map Request.pos).nodup_iff.mp separate) (ih separate path)

-- spec: logic.transport
theorem independent [DecidableEq I] (order : qs.Perm rs)
    (separate : (qs.map Request.pos).Nodup) (input : List I) :
    run val qs input = run val rs input := by
  have same : ∀ out, run val qs input = .ok out ↔ run val rs input = .ok out := by
    intro out
    rw [executed,executed]
    exact ⟨reorder order separate,reorder order.symm ((order.map Request.pos).nodup_iff.mp separate)⟩
  cases h : run val qs input with
  | ok out => exact ((same out).mp h).symm
  | error =>
    cases k : run val rs input with
    | error => rfl
    | ok out => have yes := (same out).mpr k; simp [h] at yes

end Reference.Validity.TransportOrder
