import Safety
namespace Safe
open Source

theorem callRule {s p op k Q} (h : ∀ u, ∃ v t,
    issue s p op u = some (v,t) ∧ Checks t (k v) Q) :
    Checks s (.call p op k) Q := by
  apply Checks.call
  · intro u; obtain ⟨v,t,e,_⟩ := h u; exact ⟨v,t,e⟩
  intro u v t e
  obtain ⟨w,q,d,ok⟩ := h u
  rw [e] at d
  cases d; exact ok

def atZero (x : Share) : Wallet := fun k => if k = 0 then x else .unit
abbrev z : Ptr := ⟨0,0⟩
theorem atIssue {x op u v y} (h : checkCell x op u = some (v,y)) :
    issue (atZero x) z op u = some (v,atZero y) := by
  have eq : set (atZero x) 0 y = atZero y := by
    funext k; by_cases e : k = 0 <;> simp [set,atZero,e]
  have a : atZero x 0 = x := rfl
  simp [issue,a,h,eq]

def ordinary : Code :=
  .call z .allocate fun _ =>
  .call z (.init 4) fun _ =>
  .call z .load fun v =>
  .call z (.store (v+1)) fun _ =>
  .call z .take fun w =>
  .call z .free fun _ => .done w

def closed (n : Word) : Post := fun v s => v = n ∧ s = atZero (.full .dead)
theorem ordinaryOK : Checks (atZero (.full .fresh)) ordinary (closed 5) := by
  unfold ordinary
  apply callRule; intro u
  refine ⟨0,_,atIssue (y := .full .vacant) rfl,?_⟩
  apply callRule; intro v
  refine ⟨0,_,atIssue (y := .full (.plain 4)) rfl,?_⟩
  apply callRule; intro w
  refine ⟨4,_,atIssue (y := .full (.plain 4)) rfl,?_⟩
  apply callRule; intro x
  refine ⟨0,_,atIssue (y := .full (.plain 5)) rfl,?_⟩
  apply callRule; intro y
  refine ⟨5,_,atIssue (y := .full .vacant) rfl,?_⟩
  apply callRule; intro t
  exact ⟨0,_,atIssue (y := .full .dead) rfl,.done ⟨rfl,rfl⟩⟩

def inc : Code := .call z (.add .both 1) .done
def pair : Code :=
  .call z .allocate fun _ =>
  .call z (.initAtomic 0) fun _ =>
  .fork inc inc fun _ _ =>
  .call z .takeAtomic fun v =>
  .call z .free fun _ => .done v

def halfA := atZero (.half .atomic)
def retained : Post := fun _ s => s = halfA
theorem incOK : Checks halfA inc retained := by
  apply callRule; intro u
  exact ⟨u,_,atIssue (y := .half .atomic) rfl,.done rfl⟩
theorem splitA : atZero (.full .atomic) = join halfA halfA := by
  funext k; by_cases h : k = 0 <;> simp [join,halfA,atZero,h,combine]

-- The return value needs a separate weak-memory proof.
theorem pairOK : Checks (atZero (.full .fresh)) pair (fun _ s => s = atZero (.full .dead)) := by
  unfold pair
  apply callRule; intro u
  refine ⟨0,_,atIssue (y := .full .vacant) rfl,?_⟩
  apply callRule; intro v
  refine ⟨0,_,atIssue (y := .full .atomic) rfl,?_⟩
  refine .fork splitA incOK incOK ?_
  intro x y s t l r
  change s = halfA at l
  change t = halfA at r
  rw [l,r,←splitA]
  apply callRule; intro w
  refine ⟨w,_,atIssue (y := .full .vacant) rfl,?_⟩
  apply callRule; intro t
  exact ⟨0,_,atIssue (y := .full .dead) rfl,.done rfl⟩

theorem reject {s p op u} (e : issue s p op u = none) (k Q) : ¬Checks s (.call p op k) Q := by
  intro h
  cases h with
  | call total _ =>
    obtain ⟨_,_,a⟩ := total u
    rw [e] at a; cases a
theorem bareLoad (k Q) : ¬Checks (fun _ => .unit) (.call z .load k) Q :=
  reject (u := 0) rfl _ _
theorem sameBits (v : Word) (k Q) :
    ¬Checks (atZero (.half (.plain v))) (.call z (.store v) k) Q :=
  reject (u := 0) rfl _ _
theorem noReclaim (k Q) : ¬Checks halfA (.call z .takeAtomic k) Q :=
  reject (u := 0) rfl _ _
theorem wrongMode (k Q) : ¬Checks halfA (.call z .load k) Q :=
  reject (u := 0) rfl _ _
theorem afterFree (k Q) : ¬Checks (atZero (.full .dead)) (.call z (.aload .relaxed) k) Q :=
  reject (u := 0) rfl _ _
theorem uninitialized (k Q) : ¬Checks (atZero (.full .vacant)) (.call z .load k) Q :=
  reject (u := 0) rfl _ _
theorem badCAS (k Q) :
    ¬Checks halfA (.call z (.cas .release .acquire 0 1) k) Q :=
  reject (u := 0) rfl _ _
theorem misaligned (k Q) : ¬Checks halfA (.call ⟨0,1⟩ (.aload .relaxed) k) Q :=
  reject (u := 0) rfl _ _
theorem pastEnd (k Q) : ¬Checks halfA (.call ⟨0,4⟩ (.aload .relaxed) k) Q :=
  reject (u := 0) rfl _ _

-- A single favorable guess cannot discharge a proof.
def unsafeBranch : Code := .call z (.aload .relaxed) fun v =>
  if v = 0 then .done 0 else .call z .takeAtomic .done
theorem badReply (Q) : ¬Checks halfA unsafeBranch Q := by
  intro h
  cases h with
  | call _ k =>
    have bad := k 1 1 halfA (atIssue (y := .half .atomic) rfl)
    exact noReclaim _ _ bad
end Safe
