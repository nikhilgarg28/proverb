import Reference.Validity.JoinHistoryCases

/-! Chapter 97 is proposed. Check its labeled block examples at
their common merge, without granting authority to the proposal.
The entry fact, name, and anonymous postcondition are distinct. -/
namespace Reference.Validity.JoinBlockCases
open JoinHistoryCases JoinOrigin JoinParameter JoinSignature

-- spec: elab.join
def compare (xs : List (Arm (JoinSend.Site Unit))) :=
  (JoinSource.prepare setup (fun _ => []) xs).map fun o =>
    o.plan.map fun p => (p.places,fields p.columns)

-- spec: elab.join logic.kept
theorem assigned :
    compare [arm 1 10 10 [.assign 0,writes] .broken,arm 2 4 4 [.assign 0,writes]] =
      .ok (some ([JoinCases.root],[.keep 0])) := rfl

-- spec: elab.join logic.facts.exits
theorem leaving :
    let d := {setup.source with before := ⟨[q],[],[]⟩}
    let xs := [arm 1 9 0 [writes] .returned,arm 2 2 2 [] .broken,arm 3 2 2 []]
    signature d [(0,some .whole)] xs = some ⟨[],⟨[],[],[q]⟩⟩ := rfl

-- spec: elab.join logic.facts.exits
theorem lost :
    compare [arm 1 10 0 [.learn .currentValue (.rigid 10),writes] .broken,
      arm 2 4 0 [.learn .currentValue (.rigid 4),writes]] =
      .ok (some ([JoinCases.root],[])) := rfl

-- spec: elab.join logic.kept
theorem stale :
    let xs := [arm 1 50 0 [writes] .broken,arm 2 3 3 [.assign 0,writes]]
    let c := Columns.mk [(0,JoinCases.root)] [0] []
    compare xs = .ok (some ([JoinCases.root],[.old 0 JoinCases.root,.keep 0])) ∧
      parameter setup.source.bindings c (setup.names [JoinCases.root]) (.keep 0) ≠
        prop (.ref (.content 0)) ∧
      JoinSaved.stale setup.source.bindings xs 0 JoinCases.root = true :=
    ⟨rfl,by decide,rfl⟩

end Reference.Validity.JoinBlockCases
