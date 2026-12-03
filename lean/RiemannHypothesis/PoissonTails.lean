/-
# PoissonTails.lean — Gaussian tail bounds for the hard truncation (Voie A)

This module continues `PoissonH.lean`. The former axiom
`fact64_hard_truncation_rate` (`ZetaFunction.lean`, now removed) rested on the
fact that, for the hard-truncated sum

    k_lam(u) = √u · Σ_{n ≥ 1, n·u ∈ [lam⁻¹, lam]} h(n·u),      h = h_combination,

the two *tails* (`n·u < lam⁻¹` and `n·u > lam`) are **exponentially small** in `lam`.
Here we formalise the analytic core of that statement for the **upper tail**
`n·u > lam`, which is the regime `u ≥ lam`:

* if `u ≥ lam ≥ 1` then every retained index satisfies `n·u ≥ lam`, and
* `|h(w)| ≲ exp(−π w²/2)` for `w ≥ 1` (Gaussian domination of the Hermite
  combination), so
* `|Σ_{n≥1} h(n·u)| ≤ C · exp(−π lam²/2)`,

a super-exponentially small bound `O(e^{−πlam²/2})`.  The pointwise domination
`h_combination_abs_le_exp` is the whole analytic content; everything else is
summation of a geometric series.

The *lower* tail `n·u < lam⁻¹` (i.e. `u < lam⁻¹`) is its mirror image under the
Poisson/self-duality `k(u) = k(1/u)`; that symmetry is the subject of
`poisson_summation_h_combination` in `PoissonH.lean`.
-/

import RiemannHypothesis.PoissonH

open Real Complex MeasureTheory Filter
open scoped Topology

namespace PoissonH

/-! ## Gaussian domination of the Hermite combination -/

/-- For `w ≥ 1`, the Hermite combination `h(w) = π² w² (2π w² − 3) e^{−π w²}` is
dominated by `40π · e^{−π w²/2}`.

The constant is explicit: from `|2πw² − 3| ≤ 5πw²` (valid since `w² ≥ 1`) we get
`|h(w)| ≤ 5π³ w⁴ e^{−πw²}`, and `π²w⁴ e^{−πw²/2} ≤ 8` because
`e^{t} ≥ t²/2` at `t = πw²/2`. -/
theorem h_combination_abs_le_exp {w : ℝ} (hw : 1 ≤ w) :
    |h_combination w| ≤ 40 * π * Real.exp (-(π * w ^ 2 / 2)) := by
  have hw1 : (1 : ℝ) ≤ w ^ 2 := by nlinarith [hw, sq_nonneg (w - 1)]
  -- Exact value of the absolute value (the exponential under `unfold` is `-π * w ^ 2`).
  have hval : |h_combination w| = π ^ 2 * w ^ 2 * |2 * π * w ^ 2 - 3| * Real.exp (-π * w ^ 2) := by
    unfold h_combination
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ π ^ 2 * w ^ 2),
      abs_of_pos (Real.exp_pos _)]
  -- `|2πw² − 3| ≤ 5πw²`.
  have hpi1 : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
  have hprod : (1 : ℝ) ≤ π * w ^ 2 := by
    have := mul_le_mul hpi1 hw1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ π)
    simpa using this
  have hb1 : |2 * π * w ^ 2 - 3| ≤ 5 * π * w ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hprod]
  -- Step 1: replace `|2πw² − 3|` by `5πw²`.
  have hbound2 : π ^ 2 * w ^ 2 * |2 * π * w ^ 2 - 3| * Real.exp (-π * w ^ 2)
      ≤ π ^ 2 * w ^ 2 * (5 * π * w ^ 2) * Real.exp (-π * w ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
    exact mul_le_mul_of_nonneg_left hb1 (by positivity)
  -- `π²w⁴ e^{−πw²/2} ≤ 8`, from `e^t ≥ t²/2` at `t = πw²/2`.
  have ht : (0 : ℝ) ≤ π * w ^ 2 / 2 := by positivity
  have hq : (π * w ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (π * w ^ 2 / 2) := by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith [ht]
  have hquad : π ^ 2 * w ^ 4 * Real.exp (-(π * w ^ 2 / 2)) ≤ 8 := by
    have hA : (0 : ℝ) < Real.exp (π * w ^ 2 / 2) := Real.exp_pos _
    have hqq : (π * w ^ 2 / 2) ^ 2 / 2 = π ^ 2 * w ^ 4 / 8 := by ring
    have hq' : π ^ 2 * w ^ 4 ≤ 8 * Real.exp (π * w ^ 2 / 2) := by
      rw [hqq] at hq; linarith [hq]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hA]
    exact hq'
  -- Split the exponential and conclude.
  have hexp : Real.exp (-π * w ^ 2) =
      Real.exp (-(π * w ^ 2 / 2)) * Real.exp (-(π * w ^ 2 / 2)) := by
    rw [show -π * w ^ 2 = -(π * w ^ 2 / 2) + -(π * w ^ 2 / 2) from by ring, Real.exp_add]
  have hfin : π ^ 2 * w ^ 2 * (5 * π * w ^ 2) * Real.exp (-π * w ^ 2)
      ≤ 40 * π * Real.exp (-(π * w ^ 2 / 2)) := by
    rw [hexp, show π ^ 2 * w ^ 2 * (5 * π * w ^ 2)
        = 5 * π * π ^ 2 * w ^ 4 from by ring]
    have hE : (0 : ℝ) < Real.exp (-(π * w ^ 2 / 2)) := Real.exp_pos _
    have h5 : (0 : ℝ) ≤ 5 * π := by positivity
    have step : 5 * π * (π ^ 2 * w ^ 4 * Real.exp (-(π * w ^ 2 / 2))) ≤ 5 * π * 8 :=
      mul_le_mul_of_nonneg_left hquad h5
    have step2 := mul_le_mul_of_nonneg_right step (le_of_lt hE)
    nlinarith [step2, hE]
  calc |h_combination w| = π ^ 2 * w ^ 2 * |2 * π * w ^ 2 - 3| * Real.exp (-π * w ^ 2) := hval
    _ ≤ π ^ 2 * w ^ 2 * (5 * π * w ^ 2) * Real.exp (-π * w ^ 2) := hbound2
    _ ≤ 40 * π * Real.exp (-(π * w ^ 2 / 2)) := hfin

/-! ## The upper tail of the summation is `O(e^{−πlam²/2})` -/

/-- **Upper-tail estimate.**  For `u ≥ lam ≥ 1`, the whole sum `Σ_{n≥1} h(n·u)`
(the regime where *every* retained index satisfies `n·u ≥ lam`, i.e. the upper
tail of the hard truncation) is bounded by `C · e^{−πlam²/2}` with a constant
`C = 40π / (1 − e^{−π/2})` uniform in `lam` and `u`.

This is the analytic heart of "the tail `u > lam` is `e^{−πlam²}`" in the bookkeeping
of the former hard-truncation rate: pointwise Gaussian domination plus a geometric
sum in `n`. -/
theorem tsum_h_upper_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 1 ≤ lam → ∀ u : ℝ, lam ≤ u →
      |∑' n : ℕ, (if n = 0 then 0 else h_combination ((n : ℝ) * u))|
        ≤ C * Real.exp (-(π * lam ^ 2 / 2)) := by
  refine ⟨40 * π / (1 - Real.exp (-(π / 2))), ?_, ?_⟩
  · have h1 : Real.exp (-(π / 2)) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith [pi_pos]
    have h2 : (0 : ℝ) < 1 - Real.exp (-(π / 2)) := by linarith
    exact div_pos (by positivity) h2
  intro lam hlam u hu
  have hu1 : (1 : ℝ) ≤ u := le_trans hlam hu
  have hu0 : (0 : ℝ) < u := by linarith
  let r : ℝ := Real.exp (-(π * u ^ 2 / 2))
  have hrpos : 0 < r := Real.exp_pos _
  have hr0 : 0 ≤ r := le_of_lt hrpos
  have hr1 : r < 1 := by
    have hu2 : (0 : ℝ) < u ^ 2 := by positivity
    rw [show r = Real.exp (-(π * u ^ 2 / 2)) from rfl, Real.exp_lt_one_iff]
    nlinarith [pi_pos, hu2]
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  -- Majorant `b`.
  let b : ℕ → ℝ := fun n => if n = 0 then 0 else 40 * π * r ^ n
  have hb : Summable b := by
    rw [← summable_nat_add_iff (f := b) 1]
    have htail : Summable (fun n : ℕ => 40 * π * r ^ (n + 1)) := by
      have h1 : Summable (fun n : ℕ => r ^ (n + 1)) := by
        have := hgeom.mul_right r
        simpa [pow_succ] using this
      simpa using h1.mul_left (40 * π)
    simpa [b, Nat.succ_ne_zero] using htail
  -- Pointwise bound.
  have hle_b : ∀ n : ℕ,
      ‖(if n = 0 then 0 else h_combination ((n : ℝ) * u))‖ ≤ b n := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [b]
    · have hn0 : ¬ (n = 0) := Nat.pos_iff_ne_zero.mp hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hwge1 : (1 : ℝ) ≤ (n : ℝ) * u := by nlinarith [hn1, hu1]
      have hbound := h_combination_abs_le_exp hwge1
      have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have := mul_nonneg (by linarith [hn1] : (0 : ℝ) ≤ (n : ℝ))
          (by linarith [hn1] : (0 : ℝ) ≤ (n : ℝ) - 1)
        nlinarith [this]
      have hpp : (0 : ℝ) ≤ π * u ^ 2 / 2 := by positivity
      have hmul : (0 : ℝ) ≤ ((n : ℝ) ^ 2 - (n : ℝ)) * (π * u ^ 2 / 2) :=
        mul_nonneg (by nlinarith [hn2]) hpp
      have harg : -(π * ((n : ℝ) * u) ^ 2 / 2) ≤ (n : ℝ) * (-(π * u ^ 2 / 2)) := by
        nlinarith [hmul]
      simp only [b]
      rw [ite_eq_right hn0, ite_eq_right hn0, Real.norm_eq_abs]
      refine hbound.trans ?_
      calc 40 * π * Real.exp (-(π * ((n : ℝ) * u) ^ 2 / 2))
          ≤ 40 * π * Real.exp ((n : ℝ) * (-(π * u ^ 2 / 2))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.exp_le_exp_of_le harg
        _ = 40 * π * r ^ n := by
            rw [show Real.exp ((n : ℝ) * (-(π * u ^ 2 / 2))) = r ^ n from by
              rw [show r = Real.exp (-(π * u ^ 2 / 2)) from rfl, Real.exp_nat_mul]]
  have hsummable_norm : Summable (fun n : ℕ =>
      ‖(if n = 0 then 0 else h_combination ((n : ℝ) * u))‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle_b hb
  -- The value of `∑' b`.
  have hrtsum : ∑' n : ℕ, r ^ (n + 1) = r / (1 - r) := by
    have h : ∑' n : ℕ, r ^ (n + 1) = (∑' n : ℕ, r ^ n) * r := by
      rw [← tsum_mul_right]
      exact tsum_congr (fun n => by rw [pow_succ])
    rw [h, tsum_geometric_of_lt_one hr0 hr1, div_eq_inv_mul, mul_comm]
  have htsum_b : ∑' n : ℕ, b n = 40 * π * (r / (1 - r)) := by
    rw [hb.tsum_eq_zero_add]
    have hb0 : b 0 = 0 := by simp [b]
    rw [hb0, zero_add]
    have htail : (fun n : ℕ => b (n + 1)) = (fun n : ℕ => 40 * π * r ^ (n + 1)) := by
      funext n; simp [b]
    rw [htail, tsum_mul_left, hrtsum]
  have hfinal : ∑' n : ℕ, b n
      ≤ (40 * π / (1 - Real.exp (-(π / 2)))) * Real.exp (-(π * lam ^ 2 / 2)) := by
    rw [htsum_b]
    have hE : (0 : ℝ) < Real.exp (-(π * lam ^ 2 / 2)) := Real.exp_pos _
    have hE2 : Real.exp (-(π / 2)) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith [pi_pos]
    have hE2pos : (0 : ℝ) < 1 - Real.exp (-(π / 2)) := by linarith
    have hdenpos : (0 : ℝ) < 1 - r := by linarith
    have hr_le : r ≤ Real.exp (-(π * lam ^ 2 / 2)) := by
      rw [show r = Real.exp (-(π * u ^ 2 / 2)) from rfl]
      apply Real.exp_le_exp_of_le
      have hsq : lam ^ 2 ≤ u ^ 2 := by
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ u - lam) (by linarith : (0 : ℝ) ≤ u + lam)
        nlinarith [this]
      nlinarith [pi_pos, hsq]
    have hr_le2 : r ≤ Real.exp (-(π / 2)) := by
      rw [show r = Real.exp (-(π * u ^ 2 / 2)) from rfl]
      apply Real.exp_le_exp_of_le
      have hu1sq : (1 : ℝ) ≤ u ^ 2 := by
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ u - 1) (by linarith : (0 : ℝ) ≤ u + 1)
        nlinarith [this]
      nlinarith [pi_pos, hu1sq]
    have hden : 1 - Real.exp (-(π / 2)) ≤ 1 - r := by linarith
    have hdiv : r / (1 - r) ≤ Real.exp (-(π * lam ^ 2 / 2)) / (1 - Real.exp (-(π / 2))) := by
      gcongr
    calc 40 * π * (r / (1 - r))
        ≤ 40 * π * (Real.exp (-(π * lam ^ 2 / 2)) / (1 - Real.exp (-(π / 2)))) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (40 * π / (1 - Real.exp (-(π / 2)))) * Real.exp (-(π * lam ^ 2 / 2)) := by ring
  have key : ‖∑' n : ℕ, (if n = 0 then 0 else h_combination ((n : ℝ) * u))‖ ≤ ∑' n : ℕ, b n :=
    (norm_tsum_le_tsum_norm hsummable_norm).trans (hsummable_norm.tsum_le_tsum hle_b hb)
  rw [Real.norm_eq_abs] at key
  exact key.trans hfinal

end PoissonH
