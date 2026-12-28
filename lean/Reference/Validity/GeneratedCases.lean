import Reference.Validity.GeneratedExport
import Reference.Validity.UseCases

/-! Admission, cross-module lookup and a function with a declared
measure. The number 9 identifies the ordinary indexed read in small_at.
Bound 3 supplies identity at the abstract type of only. -/
namespace Reference.Validity.GeneratedCases
open GeneratedBody GeneratedPlan GeneratedRun DecisionHeader DecisionCall
open DecisionForm DecisionInput DecisionAtom RecursiveCall CallMeasure
attribute [local instance high] instLawfulBEq

-- spec: logic.decide.fn
def owner : Owner := ⟨7,0,.free,true,true,[0],[],[]⟩

-- spec: logic.decide.fn
def resolve (e : Facts) : DecisionScan.Resolve := fun i _ =>
  ⟨⟨e.bound,fun _ => false,e⟩,if i = 9 then [8] else []⟩

-- spec: logic.decide.fn
def arg (x : Nat) (_ : Fin 1) := x

-- spec: logic.decide.fn
def below (_ x y : Nat) := y < x

-- spec: logic.decide.fn
def measure : Measure 1 Nat := ⟨[0],.natural (fun xs => xs.headD 0)⟩

-- spec: logic.decide.fn
def decreases : Evidence measure arg below where
  drop _ := .proved (fun _ _ h => Int.ofNat_lt.mpr h)
  floor _ := .missing

-- spec: logic.decide.fn
def counted : Method arg below := .declared measure decreases

-- spec: logic.decide.fn
def ordinary : Method arg below := .inferred

-- spec: logic.decide.fn
def self (i : Nat) : Form := .call i (some (publish owner))

-- spec: logic.decide.fn
def parity : Source 1 where
  owner := owner
  arity := rfl
  parameters _ := .other
  arguments _ _ := .computed
  resolve := resolve
  body := .branch 0 (.numeric 1 .nat (.equality .identity) []) (self 2)
  binding := by
    intro q mem found
    simp [requests,self] at mem
    rcases mem with rfl|rfl
    · obtain ⟨_,bad,_⟩ := found; contradiction
    · rfl

-- spec: logic.decide.fn logic.fn.total
theorem plan : check counted parity = .ok
    ⟨publish owner,counted,⟨.body,[⟨2,fun _ => .computed⟩],some .measure⟩,
     ⟨parity.body,[.primitive,.predicate (.generated 7)]⟩⟩ := rfl

-- spec: logic.decide.fn logic.fn.total
theorem structural : check ordinary parity = .error .P0312 := rfl

-- spec: logic.decide.fn
theorem admissible (e : Facts) : CanCall owner e := by simp [owner,CanCall,Has]

-- spec: logic.decide.fn
def number (r : DecisionScan.Resolve) (ctx : Scope) (i x y : Nat) :
    Term r ctx (.numeric i .nat (.equality .identity) []) (x = y) :=
  .transport (.numbers .nat x y (.equality .identity) [])
    ((UseCases.one ..).trans Int.ofNat_inj)

-- spec: logic.decide.fn logic.decide.itself
def byTwo (k : Nat) : Model parity below where
  facts _ := premises owner
  claim n := n % 2 = k
  body n := if n < 2 then n = k else (n - 2) % 2 = k
  opens n _ := by
    split
    · rename_i h; rw [Nat.mod_eq_of_lt h]
    · rename_i h; rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)]
  operands n _ smaller := by
    let R (b : Bool) := if b then n = k else (n - 2) % 2 = k
    refine .transport (.branch (decide (n < 2)) R (fun _ => number _ _ _ n k)
      (fun h => recur smaller 2 _ (by exact .tail _ (.head _)) (n - 2) ?_ (admissible _))) ?_
    · exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2)
        (Nat.le_of_not_lt (of_decide_eq_false h))) (by decide)
    · simp [R]

-- spec: logic.decide.fn
def sourceMeasure (s : Source 1) : {method : Method arg below // Projection s Unit method} :=
  ⟨counted,fun bad => nomatch bad⟩

-- spec: logic.decide.fn logic.decide.facts
theorem measured (k : Nat) :
    ∃ out, generate (byTwo k) (sourceMeasure parity) = .ok out ∧
      ∀ n a b, out.2 n a = b ↔ (DecisionFact.Fact.mk (n % 2 = k) b).holds := by
  have yes : ∃ out, generate (byTwo k) (sourceMeasure parity) = .ok out := ⟨_,rfl⟩
  obtain ⟨out,h⟩ := yes
  exact ⟨out,h,fun n a b => DecisionFact.both (((generated ..).mp h).2 n a) b⟩

-- spec: logic.decide.fn
def smallAt (needs : List Nat) : Source 2 where
  owner := {owner with parameters := [0,1],needs}
  arity := rfl
  parameters _ := .other
  arguments _ _ := .computed
  resolve := resolve
  body := .numeric 9 .nat .lt []
  binding := by
    intro q mem found
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨_,bad,_⟩ := found; contradiction

-- spec: logic.decide.fn
def plainMethod : Method (fun (x : Nat) (_ : Fin 2) => x) below := .inferred

-- spec: logic.decide.fn
theorem needs : check plainMethod (smallAt []) = .error (.body (.P0312 9)) ∧
    check plainMethod (smallAt [8]) = .ok
      ⟨⟨7,[0,1],[8],[],.generated 7,[]⟩,plainMethod,⟨.body,[],none⟩,
       ⟨(smallAt [8]).body,[.primitive]⟩⟩ := ⟨rfl,rfl⟩

-- spec: logic.decide.fn
def generic (bounds : List Nat) (site : DecisionHeader.Site) (prop : Bool) : Source 1 where
  owner := {owner with bounds,site,proposition := prop}
  arity := rfl
  parameters _ := .other
  arguments _ _ := .computed
  resolve := resolve
  body := .comparison 1 3 .identity
  binding := by
    intro q mem found
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨_,bad,_⟩ := found; contradiction

-- spec: logic.decide.fn
theorem bounds : check ordinary (generic [] .free true) = .error (.body (.P0325 1)) ∧
    check ordinary (generic [3] .inherent true) = .ok
      ⟨⟨7,[0],[],[3],.generated 7,[]⟩,ordinary,⟨.body,[],none⟩,
       ⟨.comparison 1 3 .identity,[.same 3]⟩⟩ := ⟨rfl,rfl⟩

-- spec: logic.decide.fn
theorem sites :
    check ordinary (generic [3] .trait true) = .error .placement ∧
    check ordinary (generic [3] .implementation true) = .error .placement ∧
    check ordinary (generic [3] .free false) = .error .placement := ⟨rfl,rfl,rfl⟩

-- spec: logic.decide.fn
def unbounded : Source 1 where
  owner := owner
  arity := rfl
  parameters _ := .other
  arguments _ _ := .computed
  resolve := resolve
  body := .universal 5 .noImplication (.numeric 1 .nat .le [])
  binding := by
    intro q mem found
    simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> obtain ⟨_,bad,_⟩ := found <;> contradiction

-- spec: logic.decide.fn
theorem infinite : check ordinary unbounded = .error (.body (.P0325 5)) := rfl

end Reference.Validity.GeneratedCases
