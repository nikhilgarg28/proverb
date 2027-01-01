import Reference.FinishTestSupport

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

agreementWitness discard_deep from fixture% "finish/discard/deep.prvb"
agreementWitness discard_seed2027_172 from fixture% "finish/discard/seed2027_172.prvb"
agreementWitness discard_seed9091_256 from fixture% "finish/discard/seed9091_256.prvb"

-- RFC 0239. A successful tag test consumes the linear enum before the body.
private def tokenMatch (result : Ty) (arm next : Tree) : Input :=
  ⟨{enums := [("U",{variants := [("A",[]),("B",[])]})], linearNames := ["U"]},
   {params := [("x",.val,.enumType "U")], result},
   .matchEnum "x" [(⟨"U","A",[]⟩,arm),(⟨"U","B",[]⟩,arm)] next⟩

agreementWitness finishToken from [tokenMatch .unit .done .implicitReturn]
#guard verdict [tokenMatch (.enumType "U") (.ret (.localVar "x")) .done] == some (.reject "values.moved")

end Reference.Shared.Sample
