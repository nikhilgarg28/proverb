import Proverb.CoreSpec.Lemmas
import Reference.StraightSafetyTests
import Reference.StraightProof
import Reference.FinishCore

namespace Reference.Straight.Tests
open Proverb.CoreSpec Owned Shared.Sample
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def records : Records := [("Box",{fields := [("child",.record "Guard")]}),
  ("Guard",{fields := [],drop := true})]
def take : Routine :=
  ⟨"take",{params := [("g",.val,.record "Guard")]},takeBody,dropGuard done⟩

def make (k : Input.Src) : Input.Src :=
  .var "g" (.named "Guard" [] [] []) (.assign (.loc "g")
    (.struct (.named "Guard" [] [] []) [] []) k)

def pass (f : String) (p : Place Term SortOf) (k : Input.Src) : Input.Src :=
  .var "u" (.tuple []) (.assign (.loc "u")
    (.call {callee := .fn f} [.val (.move p)] [] [] []) (.endE "u" k))

def box (k : Input.Src) : Input.Src :=
  make (.var "b" (.named "Box" [] [] []) (.assign (.loc "b")
    (.struct (.named "Box" [] [] []) [("child",.move (.loc "g"))] [])
    (.unpack (.loc "b") (pass "take" (.field (.loc "b") "child") k))))

def entry : Routine := ⟨"main",{params := []},box (.ret (.const .unit) []),transfer done⟩
def w := world records [entry,take]

theorem takeValid : Shared.CoreStage.Valid (logicFor w) w take.header take.src := by
  unfold Shared.CoreStage.Valid
  coreSteps

theorem entryValid : Shared.CoreStage.Valid (logicFor w) w entry.header entry.src := by
  unfold Shared.CoreStage.Valid
  coreSteps

theorem inhabited : Accepted records entry [take] ∧ BodyTypesInScope records [entry,take] := by
  have a := takeValid
  have b := entryValid
  unfold w at a b
  simp only [Accepted, Checked, BodyTypesInScope, a, b]
  have glue : (world records [entry,take]).glueSigs.map Prod.fst =
      [Shared.glue "Box",Shared.glue "Guard"] := rfl
  rw [glue]
  simp [world, records, RecordsOk, otherSide, leftSide, rightSide, DataTy, entry, take, box, make, pass, takeBody,
    guardTy, boxTy, transfer, start, consume, child, done, dropGuard, Straight, Path, Value, Source,
    TypesInScope, ScopedType, Shared.glue]
  exact ⟨⟨15,rfl⟩,⟨15,rfl⟩⟩

def twiceEntry : Routine := ⟨"main",{params := []},
  make (pass (Shared.glue "Guard") (.loc "g") takeBody),twice⟩

def readEntry : Routine := ⟨"main",{params := []},
  box (.ret (.copy (.field (.loc "b") "child")) []),readAgain⟩

-- The negative derivations concern exactly the programs executed above.
example : Input.body 15 twiceEntry.src = .ok twice := rfl
example : Input.body 15 readEntry.src = .ok readAgain := rfl

private theorem rootWrite {S S' : State Term SortOf} {K D x c}
    (h : Writes K D S ⟨.loc x,[]⟩ c S') (hp : S.payloads = []) :
    S' = (S.setContent x c).forget ⟨.loc x,[]⟩ := by
  have h' := h.here (by simp [State.payloadUnder,hp]) (by simp)
  rcases h' with ⟨y,l,d,hy,_,rep,rfl⟩
  change Root.loc x = Root.loc y at hy
  cases hy
  have same {T old v} (r : Replace K D T old [] c v) : v = c := by cases r; rfl
  rw [same rep]

private theorem oneArg {K D S p ps σ S' σ' ws used held}
    (args : ArgsOk (Tm := Term) (LT := SortOf) K D S [.val (.move p)] ps σ S' σ' ws used held) :
    ws = [] ∧ ∃ T t, OperandOk K D S (.move p) T t S' := by
  cases args with
  | val op _ _ tail => cases tail; exact ⟨rfl,_,_,op⟩

private theorem noGives {K S σ gs S' σ'}
    (h : GivesOk (Tm := Term) (LT := SortOf) K S σ [] gs S' σ') : S' = S := by
  cases h; rfl

private theorem callMove {K : Logic Term SortOf} {w S f p T t S'}
    (h : RValOk K (Shared.declarations K w) S (.call f [.val (.move p)] [] [] []) T t S') :
    ∃ U v S1 ls cs, OperandOk K (Shared.declarations K w) S (.move p) U v S1 ∧
      S' = (S1.addLogic ls).close cs := by
  cases h with
  | exitCall _ impossible => cases impossible
  | call passes _ _ _ writes first _ last =>
    cases passes with
    | intro _ _ _ _ _ _ args _ _ =>
      obtain ⟨rfl,_,_,op⟩ := oneArg args
      cases writes
      simp only [List.take_nil] at first
      simp only [List.drop_nil] at last
      cases noGives first
      cases noGives last
      exact ⟨_,_,_,_,_,op,rfl⟩

theorem twiceRejected : ¬ Accepted records twiceEntry [take] := by
  intro h
  have bad := h.2.2.2.2.2.2.2.2.1.2.2.2.2
  clear h
  cases bad with
  | var _ _ _ set =>
    cases set with
    | assign dest _ _ value _ setG cont =>
      cases dest
      cases value with
      | struct _ _ _ _ _ _ args _ _ _ =>
        cases args
        cases rootWrite setG rfl
        cases cont with
        | var _ _ _ set =>
          cases set with
          | assign dest _ _ rhs _ setU cont =>
            cases dest
            obtain ⟨_,_,_,_,_,op,rfl⟩ := callMove rhs
            cases op with
            | move place _ _ _ _ _ taken =>
              cases place
              cases rootWrite taken rfl
              cases rootWrite setU rfl
              cases cont with
              | endE _ _ _ _ rest =>
                cases rest with
                | var _ _ _ second =>
                  cases second with
                  | assign _ _ _ rhs _ _ _ =>
                    obtain ⟨_,_,_,_,_,op,_⟩ := callMove rhs
                    cases op with
                    | move place =>
                      cases place with
                      | loc found =>
                        have eq := congrArg (Option.map Local.content) found
                        change some Content.moved = some (Content.whole _) at eq
                        cases eq

private theorem erasedField (fs : List (String × CTy Term SortOf × Content Term SortOf))
    (U T : CTy Term SortOf) (t : Term) :
    (fs.map fun e => if e.1 = "child" then ("child",U,Content.moved) else e).lookup "child" ≠
      some (T,.whole t) := by
  induction fs with
  | nil => simp
  | cons head _ ih =>
    obtain ⟨f,v⟩ := head
    by_cases h : f = "child"
    · subst f; simp
    · have no : ("child" == f) = false := by simp [Ne.symm h]
      simpa [List.lookup,h,no] using ih

private theorem fieldMove {S S' : State Term SortOf} {K D}
    (h : Writes K D S ⟨.loc "b",[.field "child"]⟩ .moved S') (hp : S.payloads = []) :
    ∃ fs ob, S' = (S.setContent "b" (.opened fs ob)).forget ⟨.loc "b",[.field "child"]⟩ ∧
      ∀ T t, fs.lookup "child" ≠ some (T,.whole t) := by
  have h' := h.here (by simp [State.payloadUnder,hp]) (by simp; rfl)
  rcases h' with ⟨y,⟨T,a,c⟩,d,hy,_,rep,rfl⟩
  change Root.loc "b" = Root.loc y at hy
  cases hy
  change Replace K D T c [.field "child"] .moved d at rep
  cases rep with
  | opened _ inner =>
    cases inner
    refine ⟨_,_,rfl,?_⟩
    exact erasedField _ _

theorem readRejected : ¬ Accepted records readEntry [take] := by
  intro h
  have bad := h.2.2.2.2.2.2.2.2.1.2.2.2.2
  clear h
  cases bad with
  | var _ _ _ set =>
    cases set with
    | assign dest _ _ value _ setG cont =>
      cases dest
      cases value with
      | struct _ _ _ _ _ _ args _ _ _ =>
        cases args
        cases rootWrite setG rfl
        cases cont with
        | var _ _ _ set =>
          cases set with
          | assign dest _ _ rhs _ setB cont =>
            cases dest
            cases rhs with
            | struct _ _ _ _ _ _ args _ _ _ =>
              cases args with
              | cons op tail =>
                cases tail
                cases op with
                | move place _ _ _ _ _ taken =>
                  cases place
                  cases rootWrite taken rfl
                  cases rootWrite setB rfl
                  cases cont with
                  | unpackNew place =>
                    cases place with
                    | loc found =>
                      have eq := congrArg (Option.map Local.content) found
                      change some (Content.whole _) = some Content.moved at eq
                      cases eq
                  | unpack place _ _ _ _ opened body =>
                    cases place
                    cases rootWrite opened rfl
                    cases body with
                    | var _ _ _ set =>
                      cases set with
                      | assign dest _ _ rhs _ setU cont =>
                        cases dest
                        obtain ⟨_,_,_,_,_,op,rfl⟩ := callMove rhs
                        cases op with
                        | move place _ _ _ _ _ taken =>
                          obtain ⟨_,_,_,parent,rfl,_⟩ := place.field_inv
                          obtain ⟨rfl,_⟩ := parent.loc_inv
                          obtain ⟨fs,ob,rfl,missing⟩ := fieldMove taken rfl
                          cases rootWrite setU rfl
                          cases cont with
                          | endE _ _ _ _ ret =>
                            cases ret with
                            | ret _ _ _ _ op =>
                              cases op with
                              | copy place =>
                                obtain ⟨_,_,_,parent,_,parts⟩ := place.field_inv
                                obtain ⟨_,_,found⟩ := parent.loc_inv
                                have eq := congrArg (Option.map Local.content) found
                                change some (Content.opened fs ob) = some _ at eq
                                cases Option.some.inj eq
                                rcases parts with ⟨_,_,e,read⟩ | ⟨_,_,_,e,_⟩
                                · cases e; exact missing _ _ read
                                · cases e

-- Body checking alone assumes the declarations were already accepted.
-- Otherwise a write of %left could mark the vacant %right initialized.
namespace ReservedSides
def b : Place Term SortOf := .loc "b"
def entryH : Shared.Header := {params := []}
def rs : Records := [("Pair",{fields := [("%left",.unit),("%right",.unit)]})]
def body : Input.Src := .var "b" (.named "Pair" [] [] []) (.unpack b
  (.assign (.field b "%left") (.use (.const .unit)) (.ret (.copy (.field b "%right")) [])))
def code : Body := .var "b" (.named "Pair" [] [] []) (.unpack (.loc "b")
  (.assign (.field (.loc "b") "%left") (.use (.const .unit)) (.ret (.copy (.field (.loc "b") "%right")) [])))
def entry : Routine := ⟨"main",entryH,body,code⟩
example : Input.body 10 body = .ok code := rfl

theorem rejected : ¬ Accepted rs entry [] := by
  intro h
  have bad := h.1
  simp [RecordsOk, rs, otherSide, leftSide, rightSide] at bad

end ReservedSides
end Reference.Straight.Tests
