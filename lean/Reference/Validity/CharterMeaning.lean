import Reference.Validity.CharterSurface
import Reference.Validity.CharterInstall

/-! Interpret the exact positions of earlier parameters in an accepted
law header. Interpret malformed proof formulas as false. The proof of exact_signature
shows this fallback is never needed on a declared law. -/
namespace Reference.Validity.CharterMeaning
open CharterSurface CharterLaws LawTotalOrder LawMeaning

variable {R : Type} (o : Ops R)

-- spec: perm.charter
def read (xs : List R) : Expr → Option R
  | .arg i => xs[i]?
  | .empty => some o.empty
  | .join a b => do return o.join (← read xs a) (← read xs b)

-- spec: perm.charter
def holds (xs : List R) : SortOf → Prop
  | .valid a => match read o xs a with
    | some x => o.valid x
    | none => False
  | .equal a b => match read o xs a, read o xs b with
    | some x, some y => x = y
    | _, _ => False
  | _ => False

-- spec: perm.charter gen.trait.laws
def interpret (result : SortOf) (xs : List R) : List SortOf → Sig R
  | [] => .conclusion (holds o xs result)
  | .self :: ts => value fun x => interpret result (xs ++ [x]) ts
  | t :: ts => premise (holds o xs t) (interpret result xs ts)

-- spec: perm.charter gen.trait.laws
def member (h : Header) : Sig R := interpret o h.result [] h.inputs

-- spec: perm.charter gen.trait.laws
theorem exact_signature (l : Law) :
    member o (expected (.law l)) = signature o l := by
  cases l <;> rfl

-- spec: perm.charter gen.trait.laws
theorem agrees (s : Surface) (valid : stage.check s = .ok ()) (l : Law)
    (h : Header) (found : s.member (.law l) = some h) :
    Proves typed id (member o h) ↔ Proved o l := by
  have matched : Matches s := (Stage.accepts ..).mp valid
  have eq := Option.some.inj (found.symm.trans (matched.2 (.law l)))
  rw [eq,exact_signature]; rfl

-- spec: perm.charter gen.trait.laws
theorem complete (s : Surface) (h : stage.check s = .ok ()) :
    (∀ l hd, s.member (.law l) = some hd → Proves typed id (member o hd)) ↔
      ∃ r c, (CharterInstall.stage o).check r = .ok c := by
  have m : Matches s := (Stage.accepts ..).mp h
  rw [CharterInstall.possible,← agreement]
  exact ⟨fun f l => (agrees o s h l _ (m.2 _)).mp (f l _ (m.2 _)),
    fun f l hd got => (agrees o s h l hd got).mpr (f l)⟩

end Reference.Validity.CharterMeaning
