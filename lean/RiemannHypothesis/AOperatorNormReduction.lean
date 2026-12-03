/-
# AOperatorNormReduction.lean — de-axiomatization of `aOperatorNorm_le_4lam`

Les axiomes (W1) et (W2) (Weil 1952 + Rosser–Schoenfeld 1962 + von Mangoldt 1895) sont
déclarés dans `Axioms.lean`. Ce fichier conserve la réduction `(W1) + (W2) ⇒ (A)`.
-/

import RiemannHypothesis.Axioms

open Real
open Complex

namespace AOperatorNormReduction

/-! ### The reduction: (W1) + (W2) ⇒ (A) -/

/-- **The reduction (theorem).** The target `‖A_λ‖ ≤ 4λ` follows from the two
external classical inputs (W1) and (W2) by pure transitivity. -/
theorem aOperatorNorm_le_4lam_reduced (lam : ℝ) (hlam : 1 < lam) :
    aOperatorNorm lam ≤ 4 * lam := by
  have h1 := operatorNorm_le_symbol_sup lam hlam
  have h2 := weil_symbol_bound_le_4lam lam hlam
  exact le_trans h1 h2

end AOperatorNormReduction
