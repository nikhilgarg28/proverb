import Proverb.CoreSpec.Rules

/-!
# Chapter 13 core, as specified: examples

Small programs checked against the relations of `CoreSpec.Rules`, with a
toy logic. Each accepted program has a derivation; each planted mistake has
a proof that no derivation exists. The toy logic is not the kernel: it only
makes the rules concrete enough to run.
-/
namespace Proverb.CoreSpec.Examples
open Proverb.CoreSpec

/-- The toy logic's types: a permission type, a proposition, or a snapshot. -/
inductive LTy where
  | perm (name : String)
  | prop (name : String)
  | snap
  deriving DecidableEq, Repr

/-- Terms are names; a variable has the type `L` gives it, and the
proposition `"true"` has every proof. -/
def toy : Logic String LTy where
  var := id
  hasType L t A := L.lookup t = some A ∨ A = .prop "true"
  snap _ := .snap
  isPerm
    | .perm _ => true
    | _ => false
  subst _ A := A
  isVariant _ v := .prop ("is " ++ v)

/-- `consume(; k: Tok) -> bool` takes a permission by value. -/
def consumeSig : FnSig LTy :=
  { params := [], needs := [⟨"k", .val, .perm "Tok", true⟩], ret := .bool, gives := [] }

/-- `consume` takes a permission by value. `peek(; &k: Tok)`
borrows it. -/
def decls : Decls String LTy where
  fns
    | "consume" => some consumeSig
    | "peek" => some { params := [], needs := [⟨"k", .shr, .perm "Tok", true⟩],
                       ret := .bool, gives := [] }
    | _ => none
  steps _ := none
  copy
    | .bool => True
    | _ => False
  plain
    | .bool => True
    | _ => False
  variants
    | .bool => some ["true", "false"]
    | _ => none
  exitOf _ := none

/-- `fn main(; k: Tok) -> bool`. -/
def mainSig : FnSig LTy :=
  { params := [], needs := [⟨"k", .val, .perm "Tok", true⟩], ret := .bool, gives := [] }

/-- `var x: bool; x := consume(; k); return (copy x)`: the permission is used
once. -/
def useOnce : Stmt String LTy :=
  .var "x" .bool (.assign "x" (.call "consume" [] [.perm "k" .val] []) (.ret (.copy "x") []))

/-- Planted mistake: the permission is passed by value twice. -/
def useTwice : Stmt String LTy :=
  .var "x" .bool (.assign "x" (.call "consume" [] [.perm "k" .val] [])
    (.var "y" .bool (.assign "y" (.call "consume" [] [.perm "k" .val] [])
      (.ret (.copy "x") []))))

/-- Planted mistake: the permission is only borrowed, so it is left in `L`
at the return. -/
def leak : Stmt String LTy :=
  .var "x" .bool (.assign "x" (.call "peek" [] [.perm "k" .shr] []) (.ret (.copy "x") []))

example : FnChecks toy decls mainSig useOnce := by
  unfold FnChecks useOnce mainSig
  refine Checks.var (by simp [State.fresh, State.names]) ?_
  apply Checks.assign (T := .bool) rfl ⟨by simp, by simp⟩ (by simp)
  · exact RValOk.call (sig := consumeSig) (r := "r") (vs := []) (ms := []) (used := [])
      rfl rfl rfl ArgsOk.nil (by simp [apart])
      (LArgsOk.permVal rfl rfl rfl (by simp [State.pinned]) LArgsOk.nil)
      (by simp [State.fresh, State.names, State.eraseLogic]) rfl (by simp) (by simp)
      ⟨rfl, by simp, by simp, rfl⟩ (by simp)
  · apply Checks.ret (sbf := [])
    · exact OperandOk.copy rfl trivial (by
        intro h hh; simp [State.setContent, State.eraseLogic, State.addLogic] at hh)
    · exact ListedWhole.nil
    · intro e he
      simp [State.setContent, State.eraseLogic, State.addLogic] at he
      obtain ⟨a, b, hmem, rfl⟩ := he
      right; right
      exact trivial
    · simp [State.setContent, State.eraseLogic, State.addLogic]
    · exact JumpArgsOk.nil
    · intro e he
      simp [State.setContent, State.eraseLogic, State.addLogic] at he

/-- The second `consume` finds no `k` in `L`: the first took it. -/
example : ¬ FnChecks toy decls mainSig useTwice := by
  intro h
  unfold FnChecks useTwice mainSig at h
  cases h with | var _ h =>
  cases h with | assign _ _ _ hr h =>
  cases hr with | call hf _ _ ha _ hl _ _ _ _ hg _ =>
  simp [decls] at hf; subst hf
  cases ha
  cases hl with
  | permRef _ hm => exact absurd rfl hm
  | permVal _ _ _ _ hl =>
  cases hl
  obtain ⟨_, _, _, rfl⟩ := hg
  cases h with | var _ h =>
  cases h with | assign _ _ _ hr h =>
  cases hr with | call hf _ _ ha _ hl _ _ _ _ _ _ =>
  simp [decls] at hf; subst hf
  cases ha
  cases hl with
  | permRef _ hm => exact absurd rfl hm
  | permVal _ _ hk _ _ =>
  simp [consumeSig, State.setContent, State.eraseLogic, State.addLogic] at hk

/-- `peek` only borrows `k`, so it is still in `L` at the return. -/
example : ¬ FnChecks toy decls mainSig leak := by
  intro h
  unfold FnChecks leak mainSig at h
  cases h with | var _ h =>
  cases h with | assign _ _ _ hr h =>
  cases hr with | call hf _ _ ha _ hl _ _ _ _ hg _ =>
  simp [decls] at hf; subst hf
  cases ha
  cases hl with | permRef _ _ _ _ _ hl =>
  cases hl
  obtain ⟨_, _, _, rfl⟩ := hg
  cases h with | ret ho _ _ _ hj hn =>
  cases ho
  cases hj
  have := hn ("k", .perm "Tok") (by simp [State.setContent, State.addLogic])
  simp [toy] at this

end Proverb.CoreSpec.Examples
