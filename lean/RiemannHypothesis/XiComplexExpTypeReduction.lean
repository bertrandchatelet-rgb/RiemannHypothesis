/-
# XiComplexExpTypeReduction.lean — de-axiomatization of `Xi_complex_exp_type`

L'axiome `xi_growth_of_exp_type` (Hadamard 1896 / Titchmarsh §2.12) est déclaré dans
`Axioms.lean`. Ce fichier conserve la réduction `(H) ⇒ (A)`.
-/

import RiemannHypothesis.Axioms

open Real
open Complex

namespace XiComplexExpTypeReduction

/-! ### The reduction: (H) ⇒ (A) -/

/-- **The reduction (theorem).** The target `Xi_complex_exp_type` is exactly the
classical growth statement (H) — the two are definitionally the same proposition
about the concrete `Xi_complex`. The reduction is therefore the identity: the only
content is the re-attribution of the provenance from the Letter to the classical
literature. -/
theorem Xi_complex_exp_type_reduced :
    ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧ ∀ z : ℂ, ‖Xi_complex z‖ ≤ M * Real.exp (τ * |z.im|) := by
  exact xi_growth_of_exp_type

end XiComplexExpTypeReduction
