import Reference.Validity.NameSite
import Reference.Validity.NameEffect
import Reference.Validity.StrategyAccess
import Reference.Validity.RunCases
import Reference.Validity.EquationCases

/-! Resolved sites for strategy name access and static cycles.
Module [1] is a proper child of the root in tree 0. The external
root shares its printed path with the root in tree 0. -/
namespace Reference.Validity.NameCases
open NameGrant OpeningAccess NameList
open RunCases (compiler due perms)

-- spec: logic.strategy.names logic.unfold.dependencies
def root : Home := ⟨0,[]⟩
-- spec: logic.strategy.names logic.unfold.dependencies
def child : Home := ⟨0,[1]⟩
-- spec: logic.strategy.names
def caller : Caller := ⟨root,none⟩

-- spec: logic.strategy.names logic.unfold.dependencies
def maximum : Body := ⟨3,2,.direct,
  EquationCases.conditional (EquationCases.binary 4 (.slot 0) (.slot 1)) (.slot 1) (.slot 0)⟩

-- spec: logic.strategy.names logic.unfold.dependencies
def path (home : Home) : Path := ⟨5,8,true,.definition ⟨home,.free⟩ (some maximum)⟩

-- spec: logic.strategy.names
def statement : Statement := ⟨1,.other (.slot 0),[]⟩
-- spec: logic.strategy.names
def lemmaAt (id : Nat) : Path := ⟨8,id,true,.lemma false statement⟩
-- spec: logic.strategy.names
def request (ps : List Path) : Request := ⟨2,.byClosure,ps⟩

-- spec: logic.strategy.names
theorem sites :
    select caller (request []) = .ok [] ∧
    select caller ⟨2,.functionBody,[path root]⟩ = .error (.misplaced 2) ∧
    select caller ⟨3,.elsewhere,[]⟩ = .error (.misplaced 3) :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.names
theorem repeated (n : Nat) :
    collect caller (List.replicate n (path root)) =
      .ok (List.replicate n (.definition 8 maximum)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,collect,ih,List.replicate_succ]
    rfl

-- spec: logic.strategy.names
theorem limit :
    select caller (request (List.replicate 32 (path root))) =
      .ok (List.replicate 32 (.definition 8 maximum)) ∧
    select caller (request (List.replicate 33 (path root))) = .error (.tooMany 2) :=
  ⟨rfl,rfl⟩

-- spec: logic.strategy.names logic.unfold.privacy
theorem closed :
    select caller (request [path child]) = .error (.unavailable 5) ∧
    select ⟨child,none⟩ (request [path root]) = .ok [.definition 8 maximum] ∧
    select caller (request [{path root with callable := false}]) = .error (.unavailable 5) :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.names logic.unfold.dependencies
theorem external :
    select caller (request [path ⟨1,[]⟩]) = .error (.unavailable 5) ∧
    select caller (request [lemmaAt 11]) = .ok [.lemma 11 statement] ∧
    NameEffect.bodies [.lemma 11 statement] = [] := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.names
theorem invalid :
    select caller (request [path root,⟨6,2,true,.nonLogical⟩,path child]) =
      .error (.unavailable 6) ∧
    select caller (request [⟨7,2,true,.lemma true statement⟩]) = .error (.unavailable 7) ∧
    select caller (request [⟨8,2,true,.definition ⟨root,.free⟩ none⟩]) =
      .error (.unavailable 8) := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.names logic.strategy.goal
theorem symbol (k : StrategyAccess.Kernel Nat Nat) (s : StrategyTerm.Symbol) :
    StrategyAccess.admit k due (.openWith (n := 0) (.symbol s)) = .error .expectedName :=
  (StrategyAccess.symbol k due 0 s).2

-- spec: logic.strategy.names logic.strategy.run
def test (uses : NameGraph.Tree) (others : NameGraph.Declarations) (ps : List Path) :=
  (NameSite.pipeline ⟨caller,1,uses,others,7,due,perms⟩ (compiler 0)
    (P := Nat) (fun _ _ => .done (some 8))).check (request ps)

-- spec: logic.strategy.names logic.strategy.run
theorem self :
    test .empty [] [lemmaAt 1] = .error (.inr (.cycle 7)) ∧
    test (.run 1) [] [] = .error (.inr (.cycle 7)) ∧
    test (.call 1) [] [] = .ok ⟨8,⟨perms,[]⟩⟩ := ⟨rfl,rfl,rfl⟩

-- spec: logic.strategy.names logic.strategy.run
theorem circle :
    test .empty [(2,.names [lemmaAt 1])] [lemmaAt 2] = .error (.inr (.cycle 7)) ∧
    test (.join .empty (.opening 2)) [(2,.call 3),(3,.names [lemmaAt 1])] [] =
      .error (.inr (.cycle 7)) ∧
    test (.join .empty (.opening 2)) [(2,.call 3),(3,.names [lemmaAt 4])] [] =
      .ok ⟨8,⟨perms,[]⟩⟩ := ⟨rfl,rfl,rfl⟩

end Reference.Validity.NameCases
