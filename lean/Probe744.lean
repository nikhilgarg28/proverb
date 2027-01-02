import Reference.FinishTestSupport
namespace Reference.Shared.Sample
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
def inputs := fixture% "Probe744.prvb"
#eval match verdict inputs with
  | none => "accept"
  | some (.gap why) => "gap " ++ why
  | _ => "not accepted"
theorem checked : File inputs := by deriveFile
