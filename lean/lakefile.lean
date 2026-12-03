import Lake
open Lake DSL

package «RiemannHypothesis» where
  -- Package configuration for Lean 4 formalization of Connes 2026 approach
  description := "Formalization of Connes' 2026 approach to the Riemann Hypothesis"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

@[default_target]
lean_lib «RiemannHypothesis» where
  -- No executable target; this is a library of theorems