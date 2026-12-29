import Reference.Validity.PublishedOpening
import Reference.Validity.StrategyReads

/-! Check a recorded snapshot against current body versions.
An absent version covers a removed definition. A strategy replays
only for the declaration that ran it. Its dynamic read set never
becomes an additional proof input of a caller. -/
namespace Reference.Validity.ProofUpdate
open ProofInputs ProofRecheck StrategyBody StrategyEvent StrategyDemand StrategyReport

-- spec: logic.unfold.dependencies mod.check
abbrev Versions := Nat → Option Nat

-- spec: logic.unfold.dependencies mod.check
def expired (now : Versions) (u : Use) :=
  match version u with
  | none => false
  | some (id,v) => decide (now id ≠ some v)

-- spec: logic.unfold.dependencies mod.check
theorem expired_iff (now : Versions) (u : Use) :
    expired now u = true ↔ ∃ id v, version u = some (id,v) ∧ now id ≠ some v := by
  cases h : version u with
  | none => simp [expired,h]
  | some p => cases p; simp [expired,h,and_assoc]

-- spec: logic.unfold.dependencies mod.check
def stale (now : Versions) (book : Book) (a : Item) :=
  book.any fun row => affected book a row.1 && row.2.any (expired now)

-- spec: logic.unfold.dependencies mod.check
def Invalid (now : Versions) (book : Book) (a : Item) :=
  ∃ b us, (b,us) ∈ book ∧ Depends book a b ∧
    ∃ u ∈ us, ∃ id v, version u = some (id,v) ∧ now id ≠ some v

-- spec: logic.unfold.dependencies mod.check
theorem stale_iff (now : Versions) (book : Book) (a : Item) :
    stale now book a = true ↔ Invalid now book a := by
  simp only [stale,List.any_eq_true,Bool.and_eq_true,exact_change,expired_iff,
    Invalid,Prod.exists]

-- spec: logic.unfold.dependencies mod.check
theorem cause (now : Versions) (book : Book) (a : Item) (bad : Invalid now book a) :
    ∃ id v, now id ≠ some v ∧ Depends book a (.logical id) ∧
      ∃ b us, (b,us) ∈ book ∧ ∃ u ∈ us, version u = some (id,v) := by
  obtain ⟨b,us,row,path,u,mem,id,v,ver,changed⟩ := bad
  exact ⟨id,v,changed,ProofInputs.trans path
    (.via ⟨_,row,u,mem,(exact_body ..).mpr ⟨v,ver⟩⟩ .same),b,us,row,u,mem,ver⟩

-- spec: logic.unfold.dependencies mod.check
theorem clients (now : Versions) (book : Book) (a b : Item) (later : Depends book a b)
    (changed : stale now book b = true) : stale now book a = true := by
  obtain ⟨d,us,row,path,bad⟩ := (stale_iff ..).mp changed
  exact (stale_iff ..).mpr ⟨d,us,row,ProofInputs.trans later path,bad⟩

-- spec: logic.unfold.dependencies mod.check
def OnlyCalls (book : Book) (a : Item) :=
  ∀ us, (a,us) ∈ book → ∀ u ∈ us, version u = none

-- spec: logic.unfold.dependencies mod.check
theorem unchanged (now : Versions) (book : Book) (a : Item) (only : OnlyCalls book a)
    (stable : ∀ id, Direct book a (.signature id) → stale now book (.signature id) = false) :
    stale now book a = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨b,us,row,path,u,mem,id,v,ver,changed⟩ := (stale_iff ..).mp bad
  cases path with
  | same => rw [only _ row _ mem] at ver; contradiction
  | @via _ i _ d path =>
    have staleI := (stale_iff now book i).mpr
      ⟨_,us,row,path,u,mem,id,v,ver,changed⟩
    cases i with
    | signature k => rw [stable k d] at staleI; contradiction
    | logical k =>
      obtain ⟨_,r,_,m,n⟩ := d
      obtain ⟨_,eq⟩ := (exact_body ..).mp n
      rw [only _ r _ m] at eq; contradiction
    | runtime => obtain ⟨_,_,_,_,n⟩ := d; cases n

-- spec: logic.unfold.dependencies mod.check logic.strategy.crate
def recheck (now : Versions) (book : Book) (a : Item) (current : Catalog)
    (reads : List (Key × Nat)) :=
  stale now book a || StrategyReads.changed current reads

-- spec: logic.unfold.dependencies mod.check logic.strategy.crate
theorem ran {P : Type} (now : Versions) (book : Book) (a : Item) (current : Catalog)
    (c : Compiler) (g : StrategyGoal.Goal) (perms : Permissions) (p : Program P)
    (out : Output P) (ok : report c (start c g perms) p = .ok out) :
    recheck now book a current out.context.reads = true ↔
      Invalid now book a ∨ ∃ k v, .call k ∈ events p ∧
        c.catalog.body k = .defined v ∧ current.body k ≠ .defined v := by
  rw [recheck,Bool.or_eq_true,stale_iff,StrategyReads.invalidates c g perms p out ok current]

-- spec: logic.unfold.dependencies mod.check logic.strategy.crate
theorem no_run (now : Versions) (book : Book) (a : Item) (current : Catalog) :
    recheck now book a current [] = stale now book a := by simp [recheck,StrategyReads.signature_only]

-- spec: logic.unfold.dependencies logic.strategy.crate
theorem closed {P : Type} (c : Compiler) (g : StrategyGoal.Goal) (perms : Permissions)
    (p : Program P) (out : Output P) (ok : report c (start c g perms) p = .ok out)
    (k : Nat) (denied : perms.unfoldable ⟨.std,k⟩ = false) :
    out.context.permissions.unfoldable ⟨.std,k⟩ = false := by
  rw [StrategyReads.closed c g perms p out ok,denied]

end Reference.Validity.ProofUpdate
