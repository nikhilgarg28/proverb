lake build Proverb.CoreSpec.Export Proverb.CoreSpec.Instances Proverb.CoreSpec.KernelLitmus 2>&1 | tail -5
lake env lean --run scratch-review.lean
