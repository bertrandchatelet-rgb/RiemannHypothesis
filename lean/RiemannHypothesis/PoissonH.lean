/-
# PoissonH.lean — raccord `hC` ↔ `h_combination` and Poisson summation

This module belongs to the **Voie A** (hard truncation) development.  The former
axiom `fact64_hard_truncation_rate` (see `ZetaFunction.lean`) has been removed;
the material below is kept as a standalone/off-path analysis.
It connects three previously separate objects:

* the scratch Hermite eigenvector `ScratchP.hC` (from `GaussianEigen.lean`),
  for which `𝓕 hC = hC` is now proven without `sorry`;
* the project's Hermite combination `h_combination` (`Basic.lean`), which is
  the real function appearing in the definition of `k_lam_approximation`;
* the Fourier transform `khat_lam = fourierTransform (k_lam_approximation)`
  (`ZetaFunction.lean`), whose convergence to `Ξ` was the target of Fact 6.4
  on the removed hard-truncation route.

The main results here are:

1. `hC_eq_h_combination` — `hC` *is* the real combination `h_combination`.
2. `fourier_h_combination` — transfer of the eigenvector identity to
   `h_combination` (so `𝓕 h = h` at the level used by the project).
3. `khat_lam_eq_fourierTransform` — the bridge `khat_lam` ↔ `k_lam_approximation`.
4. `k_lam_approximation_apply`, `k_function_eq_E` — the hard truncation is the
   band-restricted `E`-sum of `h_combination`.
5. `h_combination_decay` — Gaussian decay `h_combination =o[cocompact] |·|^{-2}`.
6. `poisson_summation_h_combination` — **Poisson's summation formula** for
   `h_combination`, proven unconditionally from mathlib's general Poisson
   summation (`Real.tsum_eq_tsum_fourier_of_rpow_decay`).

The Poisson identity is what converts the small-`u` tail of the hard truncation
`k_lam_approximation` into a large-frequency tail of the same self-dual profile,
the mechanism used in the former proof sketch of the hard-truncation rate.
-/

import RiemannHypothesis.GaussianEigen
import RiemannHypothesis.ZetaFunction

open Real Complex MeasureTheory Filter Asymptotics
open scoped Topology
open scoped FourierTransform

namespace PoissonH

/-- `hC` (the scratch Hermite eigenvector) is exactly the real Hermite
combination `h_combination` of the project. -/
theorem hC_eq_h_combination :
    ScratchP.hC = fun u : ℝ => (h_combination u : ℂ) := by
  funext u
  unfold ScratchP.hC h_combination ScratchP.r
  rfl

/-- The Hermite combination is even. -/
theorem h_combination_neg (u : ℝ) : h_combination (-u) = h_combination u := by
  unfold h_combination
  simp only [neg_sq]

/-- `khat_lam` is literally the project's Fourier transform of
`k_lam_approximation`. -/
theorem khat_lam_eq_fourierTransform (lam : ℝ) (hlam : lam > 1) (z : ℂ) :
    khat_lam lam hlam z = fourierTransform (k_lam_approximation lam hlam) z := rfl

/-- Transfer of the `ScratchP` eigenvector identity `𝓕 hC = hC` to the
project's real function `h_combination`. -/
theorem fourier_h_combination :
    𝓕 (fun u : ℝ => (h_combination u : ℂ)) = fun u : ℝ => (h_combination u : ℂ) := by
  rw [← hC_eq_h_combination]
  exact ScratchP.fourier_hC_eq_hC

/-- `h_combination` is continuous (polynomial times a Gaussian). -/
theorem h_combination_continuous : Continuous h_combination := by
  unfold h_combination
  continuity

theorem h_combination_complex_continuous :
    Continuous (fun u : ℝ => (h_combination u : ℂ)) :=
  Complex.continuous_ofReal.comp h_combination_continuous

/-- `k_lam_approximation` is the hard truncation of the full sum
`E h_combination` (i.e. `k_function`): the `n`-th summand is kept only when
`n·u` lies in the band `[λ⁻¹, λ]`. -/
theorem k_lam_approximation_apply (lam : ℝ) (hlam : lam > 1) {u : ℝ} (hu : 0 < u) :
    k_lam_approximation lam hlam u =
      Real.sqrt u * ∑' (n : ℕ), if n = 0 then 0 else
        if (n : ℝ) * u ≥ lam⁻¹ ∧ (n : ℝ) * u ≤ lam then h_combination ((n : ℝ) * u) else 0 := by
  unfold k_lam_approximation
  rw [dite_eq_left hu]

/-- The full (untruncated) sum `k_function = E h_combination`. -/
theorem k_function_eq_E (u : ℝ) (hu : u > 0) :
    k_function u hu =
      Real.sqrt u * ∑' (n : ℕ), if n = 0 then 0 else h_combination ((n : ℝ) * u) := rfl

theorem h_combination_zero : h_combination 0 = 0 := by
  unfold h_combination; simp

/-- `h_combination u * u² → 0` at cocompact (Gaussian suppression). -/
theorem h_combination_mul_sq_tendsto :
    Tendsto (fun u : ℝ => h_combination u * u ^ 2) (cocompact ℝ) (𝓝 0) := by
  have h6 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := π) (by positivity) ((6 : ℕ) : ℝ)
  have h4 := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := π) (by positivity) ((4 : ℕ) : ℝ)
  have h6' : Tendsto (fun u : ℝ => u ^ 6 * Real.exp (-(π) * u ^ 2)) (cocompact ℝ) (𝓝 0) := by
    refine h6.congr' (Eventually.of_forall fun u => ?_)
    rw [Real.rpow_natCast,
      show |u| ^ 6 = u ^ 6 from by rw [← abs_pow u 6, abs_of_nonneg (by positivity)]]
  have h4' : Tendsto (fun u : ℝ => u ^ 4 * Real.exp (-(π) * u ^ 2)) (cocompact ℝ) (𝓝 0) := by
    refine h4.congr' (Eventually.of_forall fun u => ?_)
    rw [Real.rpow_natCast,
      show |u| ^ 4 = u ^ 4 from by rw [← abs_pow u 4, abs_of_nonneg (by positivity)]]
  have key : (fun u : ℝ => h_combination u * u ^ 2)
      = fun u => 2 * π ^ 3 * (u ^ 6 * Real.exp (-(π) * u ^ 2))
          - 3 * π ^ 2 * (u ^ 4 * Real.exp (-(π) * u ^ 2)) := by
    funext u
    unfold h_combination
    ring
  rw [key]
  simpa using (h6'.const_mul (2 * π ^ 3)).sub (h4'.const_mul (3 * π ^ 2))

/-- **Gaussian decay of the Hermite combination.** It lies in every
`O(|u|^{-b})`, in particular `O(|u|^{-2})`. -/
theorem h_combination_decay :
    (fun u : ℝ => (h_combination u : ℂ)) =o[cocompact ℝ] (fun u => |u| ^ (-(2 : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have habs : Tendsto (fun u : ℝ => |h_combination u| * u ^ 2) (cocompact ℝ) (𝓝 0) := by
    have := tendsto_zero_iff_norm_tendsto_zero.mp h_combination_mul_sq_tendsto
    refine this.congr' (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ u ^ 2)]
  have hle : ∀ᶠ u : ℝ in cocompact ℝ, |h_combination u| * u ^ 2 < c :=
    habs.eventually (isOpen_Iio.mem_nhds (by simpa using hc))
  filter_upwards [hle] with u hu
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [h_combination_zero]
  · have hpos : (0 : ℝ) < u ^ 2 := by positivity
    have hsq : |u| ^ (-(2 : ℝ)) = (u ^ 2)⁻¹ := by
      rw [Real.rpow_neg (abs_nonneg u) (2 : ℝ), Real.rpow_two, ← abs_pow u 2,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ u ^ 2)]
    rw [hsq, ← div_eq_mul_inv, le_div_iff₀ hpos]
    exact le_of_lt hu

/-- **Poisson's summation formula for the Hermite combination.**

Since `h = h_combination` is self-dual (`𝓕 h = h`, `fourier_h_combination`) and
decays like a Gaussian (`h_combination_decay`), Poisson summation reads
`Σ_{n∈ℤ} h(x+n) = Σ_{n∈ℤ} h(n) e^{2πinx}`.  This is the Poisson input that turns
the small-`u` tail of the hard truncation `k_lam_approximation` into a
large-frequency tail of the same (self-dual) profile. -/
theorem poisson_summation_h_combination (x : ℝ) :
    ∑' n : ℤ, (h_combination (x + (n : ℝ)) : ℂ) =
      ∑' n : ℤ, (h_combination (n : ℝ) : ℂ) * fourier n (x : UnitAddCircle) := by
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay
    (f := fun u : ℝ => (h_combination u : ℂ))
    h_combination_complex_continuous (b := 2) (by norm_num)
    h_combination_decay.isBigO
    (by rw [fourier_h_combination]; exact h_combination_decay.isBigO) x
  simpa only [fourier_h_combination] using h

end PoissonH
