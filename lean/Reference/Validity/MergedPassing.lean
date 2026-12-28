import Reference.Validity.MergedFrame

/-! Reconstruct an argument stream from the two lists in a checked
call. Every entry consumes precisely its own occurrences. Physical
addresses need not be injective, even on nonempty parts. -/
namespace Reference.Validity.MergedPassing
open MergedFrame MergedScope MergedRuntime BorrowSearch
open MergedOperand (Item)
open BorrowParts (Need)

-- spec: perm.merged
def remaining (xs : List Entry) (i : Nat) :=
  BorrowPaths.block i (xs.map (fun x => if x.2.isSome then (x.1.1,.tuple []) else x.1))

-- spec: perm.merged
inductive Stream (e : Env) (addr : Nat → Nat) :
    Nat → List Entry → List (Option Item) → List Binding → List Slot → Prop where
  | nil : Stream e addr i [] [] [] []
  | found : ys.map Binding.need = BorrowParts.requests i k t →
      Stream e addr (i+1) xs gs bs ps →
      Stream e addr i (((k,t),none)::xs) (none::gs) (ys ++ bs)
        (ys.map (fun b => (addr b.place,b.need.key)) ++ ps)
  | givenArg : MergedOperand.Forms h a v → Stream e addr (i+1) xs gs bs ps →
      Stream e addr i ((h,some a)::xs) (some (h,v)::gs) bs
        (v.slots.map (fun x => (addr (e.id x.1),x.2)) ++ ps)

-- spec: perm.merged
def weave (e : Env) (addr : Nat → Nat) :
    Nat → List Entry → List (Option Item) → List Binding → List Slot
  | i,(h,_)::xs,none::gs,bs =>
    let n := (BorrowParts.requests i h.1 h.2).length
    MergedLookup.slots addr (bs.take n) ++ weave e addr (i+1) xs gs (bs.drop n)
  | i,_::xs,some x::gs,bs =>
    written (addr ∘ e.id) x.2 ++ weave e addr (i+1) xs gs bs
  | _,_,_,_ => []

-- spec: perm.merged
theorem split (ys bs : List Binding) (r : ys.map Binding.need = ns) :
    (ys ++ bs).take ns.length = ys ∧ (ys ++ bs).drop ns.length = bs := by
  rw [← r,List.length_map]; simp

-- spec: perm.merged
theorem produces (e : Env) (addr : Nat → Nat) (aligned : BorrowSource.Align Accepts xs gs)
    (ok : bs.map Binding.need = remaining xs i) :
    Stream e addr i xs gs bs (weave e addr i xs gs bs) := by
  induction aligned generalizing i bs with
  | nil =>
    have eq : bs = [] := List.map_eq_nil_iff.mp ok
    subst bs; exact .nil
  | cons head _ ih =>
    cases head with
    | @missing h =>
      rcases h with ⟨k,t⟩
      change bs.map Binding.need = BorrowParts.requests i k t ++ remaining _ (i+1) at ok
      obtain ⟨ys,tail,rfl,r,next⟩ := List.map_eq_append_iff.mp ok
      rw [weave,(split ys tail r).1,(split ys tail r).2]
      exact .found r (ih next)
    | written h =>
      simp only [remaining,List.map_cons,Option.isSome,↓reduceIte,BorrowPaths.block,
        BorrowParts.requests,BorrowParts.expand,BorrowParts.fields,List.map_nil,List.nil_append] at ok
      exact .givenArg h (ih ok)

-- spec: perm.merged
theorem exact_stream (ok : Stream e addr i xs gs bs ps) : weave e addr i xs gs bs = ps := by
  induction ok with
  | nil => rfl
  | found r _ ih =>
    rw [weave,(split _ _ r).1,(split _ _ r).2,ih]; rfl
  | givenArg _ _ ih => rw [weave,ih]; rfl

-- spec: perm.merged
def assemble (e : Env) (ds : List Decl) (addr : Nat → Nat) (xs : List Entry) :=
  (run e ds xs).map (fun out => weave e addr 0 xs out.actuals out.found)

-- spec: perm.merged
def Valid (e : Env) (ds : List Decl) (addr : Nat → Nat) (xs : List Entry) (ps : List Slot) :=
  ∃ out, MergedFrame.Valid e ds xs out ∧ Stream e addr 0 xs out.actuals out.found ps

-- spec: perm.merged
theorem assembled (e : Env) (ds : List Decl) (addr : Nat → Nat) (xs : List Entry) (ps : List Slot) :
    assemble e ds addr xs = .ok ps ↔ Valid e ds addr xs ps := by
  constructor
  · rw [assemble]
    cases h : run e ds xs with
    | error => intro a; cases a
    | ok out =>
      intro a; cases a
      exact ⟨out,(MergedFrame.valid ..).mp h,produces _ _ (complete h).1 (complete h).2.2.1⟩
  · rintro ⟨out,ok,s⟩
    rw [assemble,(MergedFrame.valid ..).mpr ok,← exact_stream s]; rfl

-- spec: perm.merged
def stage (e : Env) (ds : List Decl) (addr : Nat → Nat) :=
  Stage.ofDecision (assemble e ds addr) (Valid e ds addr) (assembled e ds addr)

-- spec: perm.merged erase.phantom
def pipeline (e : Env) (ds : List Decl) (addr : Nat → Nat) (f : Nat → Bool) :=
  (stage e ds addr).thenDo (MergedRuntime.stage f)

-- spec: perm.merged erase.phantom
theorem lowered (e : Env) (ds : List Decl) (addr : Nat → Nat) (f : Nat → Bool)
    (xs : List Entry) (ps : List Pointer) :
    (pipeline e ds addr f).check xs = .ok ps ↔
      ∃ slots out, MergedFrame.Valid e ds xs out ∧
        Stream e addr 0 xs out.actuals out.found slots ∧ Pass f slots ps := by
  rw [Stage.accepts]
  change (∃ ss, Valid e ds addr xs ss ∧ Pass f ss ps) ↔ _
  constructor
  · rintro ⟨ss,⟨out,ok,s⟩,p⟩; exact ⟨ss,out,ok,s,p⟩
  · rintro ⟨ss,out,ok,s,p⟩; exact ⟨ss,⟨out,ok,s⟩,p⟩

-- spec: perm.merged
theorem aliasable (h : (pipeline e ds addr f).check xs = .ok ps) (m : p ∈ ps) :
    ∃ a, p = .mayAlias a := by
  obtain ⟨_,_,_,_,pass⟩ := (lowered ..).mp h
  exact no_promise pass p m

end Reference.Validity.MergedPassing
