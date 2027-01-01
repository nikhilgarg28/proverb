import Reference.FinishTestSupport

namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

agreementWitness discard_deep from fixture% "finish/discard/deep.prvb"
agreementWitness discard_seed2027_172 from fixture% "finish/discard/seed2027_172.prvb"
agreementWitness discard_seed9091_256 from fixture% "finish/discard/seed9091_256.prvb"

end Reference.Shared.Sample
