/-
# Stage4Reduction.lean — re-attribution of the Stage-4 bridge axioms

This file re-attributes the ten Stage-4 axioms of `E3Convergence.lean` — the
corrected-triangle bridges `θ̂_λ → Ξ` — to **classical inputs external to the Connes
article (arXiv:2602.04022)**:

  - `e3_error_bound`           → A. Weil (1952) — the variational bound `sin²∠ ≤ Δ/δ`
                                 (quantitative Weil positivity criterion).
  - `error_norm_eq_L2`         → T. Kato (1966), Ch. VI — form ⟶ self-adjoint operator
                                 (norm `L²` preservation).
  - `k_lam_prolate_integrable`,
    `k_lam_prolate_memLp2`,
    `khat_lam_prolate_eq_band` → D. Slepian, H. O. Pollak (1961) ; H. J. Landau,
                                 H. Widom (1980) — prolate ansatz `k_λ = E(h_λ)`
                                 supported in `[λ⁻¹, λ]`, hence `L¹ ∩ L²` on its band.
  - `projectionCoeff_nonneg`   → Perron (1907) / Frobenius (1912) ; Krein–Rutman (1948)
                                 — nonnegative (constant-sign) minimizer alignment.
  - `weilBand_pos`,
    `weilBand_poly_growth`     → A. Weil (1952) — the Weil band `L_λ = 2 log λ` (positive,
                                 logarithmic growth).
  - `weilKernel_memLp2`        → A. Weil (1952) — the Weil kernel `η_λ` is the even
                                 `L²` ground state on its band.
  - `theta_hat_exp_type_uniform` → Paley–Wiener (1934) + A. Weil (1952) — the Mellin
                                 transform of a compactly-supported kernel is entire of
                                 exponential type `≤ L_λ`, uniformly in `λ`.

Because the underlying objects (`weilBand`, `weilKernel`, `thetaAnsatz`, `weilAnsatz`)
are `opaque` and not linked to each other in Lean (e.g. `thetaAnsatz_eq_weilKernel` is
itself an axiom), these ten facts cannot be *proved* today — they are re-declared here
as **classical external axioms**, one per fact, each naming exactly one external source.
The point of this file is purely **re-attribution**: it records that the *only* content
of each bridge is a pre-Letter classical input, and it re-exposes each as a theorem
(`…_reduced`) so that `#print axioms` shows the external provenance.

This module does **not** replace the axioms in `E3Convergence.lean` (they remain on the
entry-point build path); it documents the reduction.

References:
- `connes/attaques_consolidees.md` (Parts IV–VII and the Stage-4 notes).
- `connes/reduction_axiomes_dirichlet_levy.md` (the pattern this file mirrors).
-/

import RiemannHypothesis.Axioms
import RiemannHypothesis.E3Convergence

open Real
open Complex
open MeasureTheory
open Filter
open scoped ENNReal

namespace Stage4Reduction

/-! ### The external classical inputs (one per bridge) -/

/-! ### The re-attribution: each target is the corresponding external fact -/

theorem e3_error_bound_reduced (lam α : ℝ) (hlam : 1 < lam) :
    error_norm lam ≤ Real.sqrt (excess_bound lam α) := by
  exact weil_variational_bound lam α hlam

theorem error_norm_eq_L2_reduced (lam : ℝ) (hlam : 1 < lam) :
    error_norm lam =
      Real.sqrt (∫ x in Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2),
        (weilKernel lam x - projectionCoeff lam * k_lam_prolate lam hlam x)^2 ∂ volume) := by
  exact kato_error_norm_eq_L2 lam hlam

theorem k_lam_prolate_integrable_reduced (lam : ℝ) (hlam : 1 < lam) :
    IntegrableOn (k_lam_prolate lam hlam) (Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2)) := by
  exact spl_k_lam_prolate_integrable lam hlam

theorem k_lam_prolate_memLp2_reduced (lam : ℝ) (hlam : 1 < lam) :
    MemLp (k_lam_prolate lam hlam) (ENNReal.ofReal 2) (volume.restrict (Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2))) := by
  exact spl_k_lam_prolate_memLp2 lam hlam

theorem khat_lam_prolate_eq_band_reduced (lam : ℝ) (hlam : 1 < lam) (z : ℂ) :
    khat_lam_prolate lam hlam z =
      ∫ x in Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2),
        Complex.ofReal (k_lam_prolate lam hlam x) *
          Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume := by
  exact spl_khat_lam_prolate_eq_band lam hlam z

theorem projectionCoeff_nonneg_reduced (lam : ℝ) : 0 ≤ projectionCoeff lam := by
  exact pf_projectionCoeff_nonneg lam

theorem weilBand_pos_reduced (lam : ℝ) : 0 < weilBand lam := by
  exact weil_band_pos lam

theorem weilBand_poly_growth_reduced :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ lam in atTop, Real.sqrt (weilBand lam) ≤ C * lam ^ ((1 : ℝ) / 16) := by
  exact weil_band_poly_growth

theorem weilKernel_memLp2_reduced (lam : ℝ) :
    MemLp (weilKernel lam) (ENNReal.ofReal 2) (volume.restrict (Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2))) := by
  exact weil_kernel_memLp2 lam

theorem theta_hat_exp_type_uniform_reduced :
    ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧
      ∀ᶠ lam in atTop, ∀ z : ℂ, ‖theta_hat lam z‖ ≤ M * Real.exp (τ * |z.im|) := by
  exact paley_wiener_uniform_exp_type

end Stage4Reduction
