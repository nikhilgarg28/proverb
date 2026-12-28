import Reference.Validity
import Reference.EquivalenceSites
import Reference.ConstHeadSites
import Reference.TransformRegistry
set_option maxHeartbeats 12000000 in
register_transforms (include_str "Validity/transforms.json") covering (include_str "Validity/clauses.json")
