import Reference.Finish
import Reference.FinishCore

/-! The source texts are tied to derivations by printing resolved syntax.
This is a witness for these three files, not a general parser theorem. -/
namespace Reference.Shared.Finish

def Requirement.text : Requirement → String
  | .bound x => "@(" ++ x.name ++ " < N)"
  | .distinct x y => "@(" ++ x.name ++ " !== " ++ y.name ++ ")"

def Tail.text : Tail → String
  | .read x f k => "    let n = " ++ x ++ "." ++ f ++ ";\n" ++ k.text
  | .swap a b => "    swap(&mut xs[" ++ a.name ++ "], &mut xs[" ++ b.name ++ "]);\n"

def Source.text (p : Source) : String :=
  "use std::mem::swap;
struct Reader { n: u32 }
impl Drop for Reader { fn drop(&mut self) {} }
fn consume(r: Reader) {}
fn finish(c: bool, r: Reader, xs: &mut [u32; N], i: usize, j: usize)
    needs(" ++ String.intercalate ", " (p.needs.map Requirement.text) ++ ")
{
    if c { consume(r); }
" ++ p.body.text ++ "}
const N: usize = " ++ toString p.addends.1 ++ " + " ++ toString p.addends.2 ++ ";
"

-- spec: values.open.join core.check.join
-- The entry computed from the two source edges is the very state used
-- to check the Core continuation. Neither the header nor the cleanup
-- outcome is supplied to the source rules by the witness.
theorem sameJoin : ∃ take j, joinReader (initial sig) = some (take, j) ∧
    j.entry = joined ∧ j.unavailable = ["r"] ∧
    Proverb.CoreSpec.Enters logic decls start [] [] j.unavailable ["r"] [] j.entry :=
  ⟨_, _, rfl, rfl, rfl, enters⟩

def Witness (text : String) (rules : Option Separation) (v : Verdict Core) : Prop :=
  ∃ p : Source, p.text = text ∧ Derives p rules v

def bounds : List Requirement := [.bound .i, .bound .j]
def ok : Source := ⟨bounds ++ [.distinct .i .j], .swap .i .j, (2, 2)⟩
def missing : Source := { ok with needs := bounds }
def readBack : Source := { ok with body := .read "r" "n" ok.body }

-- spec: const.eval.order
example : typeStep ok none = .blocked "N" := rfl

-- spec: values.open.join core.check.join core.check.call core.check.apart
theorem accepted : Witness (include_str "finish/ok.prvb") (some separation)
    (.accept ⟨sig, finishBody⟩) :=
  ⟨ok, by decide +kernel, .checked rfl rfl rfl finishChecks⟩

-- spec: values.exclusive.elements
-- Both declared bounds hold when the arguments designate the same cell.
theorem overlap : ∃ i j : Nat, i < 4 ∧ j < 4 ∧ ¬ i ≠ j :=
  ⟨0, 0, by decide, by decide, by decide⟩

-- spec: elab.hole values.exclusive.elements
theorem missingProof : Witness (include_str "finish/missing.prvb") (some separation)
    (.reject "elab.hole" "swap.apart") :=
  ⟨missing, by decide +kernel, .elaboration rfl rfl rfl⟩

-- spec: values.open.join
theorem readMoved : Witness (include_str "finish/read.prvb") (some separation)
    (.reject "values.open.join" "r.n") :=
  ⟨readBack, by decide +kernel, .source rfl rfl⟩

-- spec: elab.element values.exclusive.elements
theorem missingRule : Witness (include_str "finish/ok.prvb") none
    (.unspecified "swap.apart") :=
  ⟨ok, by decide +kernel, .gap rfl rfl⟩

end Reference.Shared.Finish
