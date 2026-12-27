import Lake
open Lake DSL

package «relative-error-norm-feedback»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "20c73142afa995ac9c8fb80a9bb585a55ca38308"

@[default_target]
lean_lib NormFeedback where
  srcDir := "lean"
  roots := #[`PrivateStop, `Advice, `FreePlane, `Ramp, `EdgeFlat, `SmallStop, `BlockStop]
