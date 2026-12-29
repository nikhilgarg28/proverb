import Reference.Validity.JoinView
import Reference.Validity.ArrivalMerge

/-! The Core paths have already performed any required cleanup.
The exceptional whole/moved split is therefore only for a plain,
unborrowed owned local. No implicit drop occurs here. -/
namespace Reference.Validity.JoinState
open JoinJump ArrivalShape ArrivalMerge VersionPath

-- spec: core.check.join core.check.loop
inductive Site where
  | ordinary | top | exit
  deriving DecidableEq

-- spec: core.check.join core.check.loop
structure Local where
  home : Nat
  policy : Policy

-- spec: core.check.join core.check.loop
structure Edge (S : Type) where
  jump : Jump S
  opened : Nat → Option (List Shape)

variable {S : Type}

-- spec: core.check.join core.check.loop
def atHome (n : Nat) (e : Edge S) : Shape :=
  match e.jump.now.contents ⟨n,[]⟩ with
  | some _ => .whole
  | none => match e.opened n with
    | some fs => .opened fs
    | none => .moved

-- spec: core.check.join core.check.loop
theorem available (n : Nat) (e : Edge S) :
    atHome n e = .whole ↔ ∃ t, e.jump.now.contents ⟨n,[]⟩ = some t := by
  rw [atHome]
  cases e.jump.now.contents ⟨n,[]⟩ <;> cases e.opened n <;> simp

-- spec: core.check.join core.check.loop
def Permitted (site : Site) (s : Shape) :=
  site = .exit → Atomic s

-- spec: core.check.join core.check.loop
def permitted (site : Site) (s : Shape) :=
  decide (site ≠ .exit) || atomic s

-- spec: core.check.join core.check.loop
theorem legal (site : Site) (s : Shape) : permitted site s = true ↔ Permitted site s := by
  simp only [permitted,Bool.or_eq_true,decide_eq_true_eq,atom,Permitted]
  cases site <;> simp

-- spec: core.check.join core.check.loop
def Flex (site : Site) (p : Policy) :=
  site ≠ .top ∧ p.home = .freeLocal ∧ p.duty = .plain

-- spec: core.check.join core.check.loop
def flex (site : Site) (p : Policy) :=
  decide (site ≠ .top) && (decide (p.home = .freeLocal) && decide (p.duty = .plain))

-- spec: core.check.join core.check.loop
theorem flexible (site : Site) (p : Policy) : flex site p = true ↔ Flex site p := by
  simp only [flex,Flex,Bool.and_eq_true,decide_eq_true_eq]

-- spec: core.check.join core.check.loop
def Result (site : Site) (p : Policy) (xs : List Shape) (dst : Option Shape) :=
  (xs = [] ∧ dst = none) ∨
  (∃ s, Same xs s ∧ Permitted site s ∧ dst = some s) ∨
  (Mixed xs ∧ Flex site p ∧ dst = some .moved)

-- spec: core.check.join core.check.loop
def resolve (site : Site) (p : Policy) (xs : List Shape) : Except Unit (Option Shape) :=
  if xs.isEmpty then .ok none
  else if mixed xs && flex site p then .ok (some .moved)
  else match uniform xs with
    | some a => if permitted site a then .ok (some a) else .error ()
    | none => .error ()

-- spec: core.check.join core.check.loop
theorem resolved (site : Site) (p : Policy) (xs : List Shape) (dst : Option Shape) :
    resolve site p xs = .ok dst ↔ Result site p xs dst := by
  have mix : (mixed xs && flex site p) = true ↔ Mixed xs ∧ Flex site p := by
    rw [Bool.and_eq_true,split_iff,flexible]
  constructor
  · rw [resolve]; split
    · next nil => intro eq; cases eq; exact .inl ⟨List.isEmpty_iff.mp nil,rfl⟩
    · split
      · next m => intro eq; cases eq; exact .inr (.inr ⟨(mix.mp m).1,(mix.mp m).2,rfl⟩)
      · split
        · next s eq =>
          split
          · intro h; cases h
            exact .inr (.inl ⟨_,(uniform_iff ..).mp eq,(legal ..).mp ‹_›,rfl⟩)
          · intro h; cases h
        · intro h; cases h
  · rintro (⟨rfl,rfl⟩|⟨a,same,ok,rfl⟩|⟨m,allow,rfl⟩)
    · rfl
    · rw [resolve,ite_eq_right (fun h => same.1 (List.isEmpty_iff.mp h)),
        ite_eq_right (fun h => disjoint same (mix.mp h).1),(uniform_iff ..).mpr same]
      exact ite_eq_left ((legal ..).mpr ok)
    · have ne : xs.isEmpty ≠ true := by
        intro h; rw [List.isEmpty_iff.mp h] at m; cases m.1
      rw [resolve,ite_eq_right ne,ite_eq_left (mix.mpr ⟨m,allow⟩)]

-- spec: core.check.join core.check.loop
def stage (site : Site) (p : Policy) : Stage (List Shape) (Option Shape) Unit :=
  Stage.ofDecision (resolve site p) (Result site p) (resolved site p)

-- spec: core.check.join core.check.loop
theorem at_entry (h : Result .top p (a::xs) dst) :
    dst = some a ∧ ∀ b ∈ xs, b = a := by
  rcases h with ⟨bad,_⟩|⟨s,eq,_,rfl⟩|⟨_,no,_⟩
  · cases bad
  · cases eq.2 a List.mem_cons_self
    exact ⟨rfl,fun b m => eq.2 b (.tail _ m)⟩
  · exact (no.1 rfl).elim

-- spec: core.check.join core.check.loop
theorem no_partial (h : Result .exit p xs (some s)) : Atomic s := by
  rcases h with ⟨_,eq⟩|⟨_,_,ok,eq⟩|⟨_,_,eq⟩
  · cases eq
  · cases eq; exact ok rfl
  · cases eq; exact .inr rfl

-- spec: core.check.join core.check.loop values.open.join
theorem agrees (h : Result site p xs dst) : Rule p xs dst := by
  rcases h with empty|⟨s,e,_,rfl⟩|⟨m,⟨_,a,b⟩,rfl⟩
  · exact .inl empty
  · exact .inr (.inl ⟨_,e,rfl⟩)
  · exact .inr (.inr ⟨⟨m,a⟩,by rw [b]; decide,rfl⟩)

end Reference.Validity.JoinState
