/-
# Fact64Bounds.lean — bornes exponentielles et intégrabilité pour l'IPP de `Xi`

Ce fichier regroupe les estimations B2/B3 nécessaires à la dé-axiomatisation de
`Xi_complex_agrees` :

* décroissance exponentielle de `ψ = thetaFunction`, `ψ′` et `ψ″` sur `[1, ∞)` ;
* intégrabilité des produits `x^a·ψ`, `x^a·ψ′`, `x^a·ψ″` sur `Ioi 1` ;
* intégrabilité de `ippG t` sur `Ioi 1` ;
* convergence de `ippW t` vers `0` en `+∞` ;
* formule `∫_{x∈Ioi 1} ippG t x = 1/2`.

Les résultats sont dans le namespace `Fact64Bounds` pour ne pas polluer
`Fact62Explicit`.
-/
import RiemannHypothesis.Fact62Explicit

open scoped BigOperators Real Topology
open scoped Topology
open Complex MeasureTheory

noncomputable section

namespace Fact64Bounds

open Filter

/-- **Marche de décroissance.** Pour `n ≥ 1` et `x ≥ 1` :
`e^{−n²πx} ≤ e^{−n²π}·e^{−π(x−1)}`. -/
lemma exp_decay_step (n : ℕ) (hn : n ≠ 0) (x : ℝ) (hx : 1 ≤ x) :
    Real.exp (-((n : ℝ) ^ 2) * π * x) ≤
      Real.exp (-((n : ℝ) ^ 2) * π) * Real.exp (-(π * (x - 1))) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    nlinarith
  have key : 0 ≤ π * ((n : ℝ) ^ 2 - 1) * (x - 1) :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by linarith)
  nlinarith [key]

lemma thetaFunction_nonneg (x : ℝ) : 0 ≤ thetaFunction x := by
  unfold thetaFunction
  exact tsum_nonneg (fun n => by
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false]
      positivity)

lemma thetaFunction_deriv_nonpos (x : ℝ) (hx : 0 < x) : deriv thetaFunction x ≤ 0 := by
  rw [fact62_thetaFunction_deriv_eq x hx]
  exact tsum_nonpos (fun n => by
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false]
      have h : 0 ≤ ((n : ℝ) ^ 2) * π * Real.exp (-((n : ℝ) ^ 2) * π * x) := by positivity
      nlinarith)

lemma thetaFunction''_nonneg (x : ℝ) (hx : 0 < x) :
    0 ≤ Fact64IPP.thetaFunction'' x := by
  unfold Fact64IPP.thetaFunction''
  exact tsum_nonneg (fun n => by
    by_cases hn : n = 0
    · simp [Fact64IPP.g62'', hn]
    · simp only [Fact64IPP.g62'', hn, ite_false]
      positivity)

lemma thetaFunction_deriv_le (x : ℝ) (hx : 1 ≤ x) :
    |deriv thetaFunction x| ≤
      (-deriv thetaFunction 1) * Real.exp (-(π * (x - 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hd : deriv thetaFunction x = ∑' n : ℕ, g62' n x := by
    simpa using (fact62_thetaFunction_deriv x hx0).deriv
  have hd1 : deriv thetaFunction 1 = ∑' n : ℕ, g62' n 1 := by
    simpa using (fact62_thetaFunction_deriv 1 zero_lt_one).deriv
  have hsum_x : Summable (fun n : ℕ => -g62' n x) := by
    refine (fact62_summable_theta_deriv x hx0).congr (fun n => ?_)
    by_cases hn : n = 0
    · simp [g62', hn]
    · simp only [g62', hn, ite_false]
      ring
  have hsum_1 : Summable (fun n : ℕ => -g62' n 1) := by
    refine (fact62_summable_theta_deriv 1 zero_lt_one).congr (fun n => ?_)
    by_cases hn : n = 0
    · simp [g62', hn]
    · simp only [g62', hn, ite_false]
      ring
  have hle : ∀ n : ℕ, -g62' n x ≤ -g62' n 1 * Real.exp (-(π * (x - 1))) := by
    intro n
    by_cases hn : n = 0
    · simp [g62', hn]
    · have hgx : -g62' n x =
          ((n : ℝ) ^ 2) * π * Real.exp (-((n : ℝ) ^ 2) * π * x) := by
        simp only [g62', hn, ite_false]
        ring
      have hg1 : -g62' n 1 =
          ((n : ℝ) ^ 2) * π * Real.exp (-((n : ℝ) ^ 2) * π * 1) := by
        simp only [g62', hn, ite_false]
        ring
      rw [hgx, hg1]
      have h1exp : Real.exp (-((n : ℝ) ^ 2) * π * 1) = Real.exp (-((n : ℝ) ^ 2) * π) := by
        norm_num
      rw [h1exp]
      have hstep := exp_decay_step n hn x hx
      have hcoef : 0 ≤ ((n : ℝ) ^ 2) * π := by positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep hcoef
  have h1 : -deriv thetaFunction x = ∑' n : ℕ, -g62' n x := by
    rw [hd, tsum_neg]
  have h2 : -deriv thetaFunction 1 = ∑' n : ℕ, -g62' n 1 := by
    rw [hd1, tsum_neg]
  have hr : -deriv thetaFunction x ≤ (-deriv thetaFunction 1) * Real.exp (-(π * (x - 1))) := by
    rw [h1, h2, ← tsum_mul_right]
    exact hsum_x.tsum_le_tsum hle (hsum_1.mul_right _)
  have hnonpos : deriv thetaFunction x ≤ 0 := thetaFunction_deriv_nonpos x hx0
  rw [abs_of_nonpos hnonpos]
  exact hr

lemma thetaFunction''_le (x : ℝ) (hx : 1 ≤ x) :
    |Fact64IPP.thetaFunction'' x| ≤
      Fact64IPP.thetaFunction'' 1 * Real.exp (-(π * (x - 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsum_x : Summable (fun n : ℕ => Fact64IPP.g62'' n x) := by
    refine (Fact64IPP.fact64_summable_theta_second_deriv x hx0).congr (fun n => ?_)
    by_cases hn : n = 0
    · simp [Fact64IPP.g62'', hn]
    · simp only [Fact64IPP.g62'', hn, ite_false]
      congr 1
      ring
  have hsum_1 : Summable (fun n : ℕ => Fact64IPP.g62'' n 1) := by
    refine (Fact64IPP.fact64_summable_theta_second_deriv 1 zero_lt_one).congr (fun n => ?_)
    by_cases hn : n = 0
    · simp [Fact64IPP.g62'', hn]
    · simp only [Fact64IPP.g62'', hn, ite_false]
      congr 1
      ring
  have hle : ∀ n : ℕ, Fact64IPP.g62'' n x ≤
      Fact64IPP.g62'' n 1 * Real.exp (-(π * (x - 1))) := by
    intro n
    by_cases hn : n = 0
    · simp [Fact64IPP.g62'', hn]
    · have hgx : Fact64IPP.g62'' n x =
          ((n : ℝ) ^ 2 * π) ^ 2 * Real.exp (-((n : ℝ) ^ 2) * π * x) := by
        simp only [Fact64IPP.g62'', hn, ite_false]
      have hg1 : Fact64IPP.g62'' n 1 =
          ((n : ℝ) ^ 2 * π) ^ 2 * Real.exp (-((n : ℝ) ^ 2) * π * 1) := by
        simp only [Fact64IPP.g62'', hn, ite_false]
      rw [hgx, hg1]
      have h1exp : Real.exp (-((n : ℝ) ^ 2) * π * 1) = Real.exp (-((n : ℝ) ^ 2) * π) := by
        norm_num
      rw [h1exp]
      have hstep := exp_decay_step n hn x hx
      have hcoef : 0 ≤ ((n : ℝ) ^ 2 * π) ^ 2 := by positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstep hcoef
  have hmain : Fact64IPP.thetaFunction'' x ≤
      Fact64IPP.thetaFunction'' 1 * Real.exp (-(π * (x - 1))) := by
    change (∑' n : ℕ, Fact64IPP.g62'' n x) ≤
      (∑' n : ℕ, Fact64IPP.g62'' n 1) * Real.exp (-(π * (x - 1)))
    rw [← tsum_mul_right]
    exact hsum_x.tsum_le_tsum hle (hsum_1.mul_right _)
  rw [abs_of_nonneg (thetaFunction''_nonneg x hx0)]
  exact hmain

lemma measurable_thetaFunction : Measurable thetaFunction := by
  unfold thetaFunction
  exact Measurable.tsum (fun n : ℕ => by
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false]
      fun_prop)

lemma summable_g62 (y : ℝ) (hy : 0 < y) : Summable (fun n : ℕ => g62 n y) := by
  refine (summable_nat_add_iff (f := fun n : ℕ => g62 n y) 1).mp ?_
  refine Summable.congr (fact62_summable_theta_shift y hy) (fun n => ?_)
  simp only [g62]
  rw [ite_eq_right (Nat.succ_ne_zero n)]
  congr 1
  push_cast
  ring

lemma thetaFunction_le_exp (x : ℝ) (hx : 1 ≤ x) :
    thetaFunction x ≤ thetaFunction 1 * Real.exp (-(π * (x - 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsum1 : Summable (fun n : ℕ => g62 n 1 * Real.exp (-(π * (x - 1)))) :=
    (summable_g62 1 zero_lt_one).mul_right _
  have hle : ∀ n : ℕ, g62 n x ≤ g62 n 1 * Real.exp (-(π * (x - 1))) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [g62]
    · simp only [g62, ite_eq_right hn]
      simpa using exp_decay_step n hn x hx
  calc thetaFunction x = ∑' n : ℕ, g62 n x := rfl
    _ ≤ ∑' n : ℕ, g62 n 1 * Real.exp (-(π * (x - 1))) :=
        (summable_g62 x hx0).tsum_le_tsum hle hsum1
    _ = (∑' n : ℕ, g62 n 1) * Real.exp (-(π * (x - 1))) := tsum_mul_right
    _ = thetaFunction 1 * Real.exp (-(π * (x - 1))) := rfl

lemma aestronglyMeasurable_rpow_mul_of (a : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi 1))) :
    AEStronglyMeasurable (fun x : ℝ => x ^ a * f x) (volume.restrict (Set.Ioi 1)) := by
  have hxpow : AEStronglyMeasurable (fun x : ℝ => x ^ a) (volume.restrict (Set.Ioi 1)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    exact (Real.continuousAt_rpow_const x a
      (Or.inl (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))))).continuousWithinAt
  exact hxpow.mul hf

lemma integrableOn_rpow_mul_of_bound (a : ℝ) (ha : -1 < a) {f : ℝ → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi 1)))
    (hbound : ∀ᵐ x ∂(volume.restrict (Set.Ioi 1)),
      ‖f x‖ ≤ C * Real.exp (-(π * (x - 1)))) :
    IntegrableOn (fun x : ℝ => x ^ a * f x) (Set.Ioi 1) := by
  have hbase : IntegrableOn (fun x : ℝ => x ^ a * Real.exp (-π * x)) (Set.Ioi 1) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow ha one_pos Real.pi_pos).mono_set
      (fun x hx => lt_trans zero_lt_one (Set.mem_Ioi.mp hx))
    simpa only [Real.rpow_one] using h
  have hg : IntegrableOn
      (fun x : ℝ => (C * Real.exp π) * (x ^ a * Real.exp (-π * x)))
      (Set.Ioi 1) := hbase.const_mul _
  refine hg.mono' (aestronglyMeasurable_rpow_mul_of a hf) ?_
  filter_upwards [hbound, self_mem_ae_restrict measurableSet_Ioi] with x hfb hx
  have hx0 : 0 < x := lt_trans zero_lt_one (Set.mem_Ioi.mp hx)
  have hxpow : 0 ≤ x ^ a := Real.rpow_nonneg hx0.le a
  have hexp : Real.exp (-(π * (x - 1))) = Real.exp π * Real.exp (-π * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc ‖x ^ a * f x‖ = x ^ a * ‖f x‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hxpow]
    _ ≤ x ^ a * (C * Real.exp (-(π * (x - 1)))) :=
        mul_le_mul_of_nonneg_left hfb hxpow
    _ = (C * Real.exp π) * (x ^ a * Real.exp (-π * x)) := by
        rw [hexp]
        ring

lemma integrableOn_rpow_mul_theta (a : ℝ) (ha : -1 < a) :
    IntegrableOn (fun x : ℝ => x ^ a * thetaFunction x) (Set.Ioi 1) := by
  refine integrableOn_rpow_mul_of_bound (C := thetaFunction 1) a ha
    measurable_thetaFunction.aestronglyMeasurable.restrict ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (thetaFunction_nonneg x)]
  exact thetaFunction_le_exp x hx1

lemma integrableOn_rpow_mul_deriv_theta (a : ℝ) (ha : -1 < a) :
    IntegrableOn (fun x : ℝ => x ^ a * deriv thetaFunction x) (Set.Ioi 1) := by
  refine integrableOn_rpow_mul_of_bound (C := -deriv thetaFunction 1) a ha ?_ ?_
  · exact (measurable_deriv thetaFunction).aestronglyMeasurable.restrict
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
    simpa only [Real.norm_eq_abs] using thetaFunction_deriv_le x hx1

lemma measurable_thetaFunction'' : Measurable Fact64IPP.thetaFunction'' := by
  unfold Fact64IPP.thetaFunction''
  refine Measurable.tsum (fun n : ℕ => ?_)
  by_cases hn : n = 0
  · subst n
    have h0 : Fact64IPP.g62'' 0 = fun _ : ℝ => 0 := by
      funext x
      simp [Fact64IPP.g62'']
    rw [h0]
    exact measurable_const
  · have hn' : Fact64IPP.g62'' n =
        fun y : ℝ => ((n : ℝ)^2 * π)^2 * Real.exp (-((n : ℝ)^2) * π * y) := by
      funext y
      simp only [Fact64IPP.g62'']
      rw [ite_eq_right hn]
    rw [hn']
    fun_prop

lemma integrableOn_rpow_mul_theta'' (a : ℝ) (ha : -1 < a) :
    IntegrableOn (fun x : ℝ => x ^ a * Fact64IPP.thetaFunction'' x) (Set.Ioi 1) := by
  refine integrableOn_rpow_mul_of_bound (C := Fact64IPP.thetaFunction'' 1) a ha ?_ ?_
  · exact measurable_thetaFunction''.aestronglyMeasurable.restrict
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
    simpa only [Real.norm_eq_abs] using thetaFunction''_le x hx1

lemma aestronglyMeasurable_cos_log (c : ℝ) :
    AEStronglyMeasurable (fun x : ℝ => Real.cos (c * Real.log x))
      (volume.restrict (Set.Ioi 1)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro x hx
  have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))
  have hlog : ContinuousAt (fun y : ℝ => c * Real.log y) x :=
    continuousAt_const.mul (Real.continuousAt_log hx0)
  exact (Real.continuous_cos.continuousAt.comp hlog).continuousWithinAt

lemma ippG_eq_sum (t x : ℝ) (hx : 0 < x) :
    Fact62Explicit.ippG t x =
      6 * ((x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
        Real.cos ((1 / 2) * t * Real.log x)) +
      4 * ((x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
        Real.cos ((1 / 2) * t * Real.log x)) +
      (1 / 4 + t ^ 2) * ((x ^ (-3 / 4 : ℝ) * thetaFunction x) *
        Real.cos ((1 / 2) * t * Real.log x)) := by
  have hx45 : x ^ (1 / 4 : ℝ) * x = x ^ (5 / 4 : ℝ) := by
    calc x ^ (1 / 4 : ℝ) * x = x ^ (1 / 4 : ℝ) * x ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = x ^ ((1 / 4 : ℝ) + 1) := (Real.rpow_add hx _ _).symm
      _ = x ^ (5 / 4 : ℝ) := by norm_num
  have hx43 : x ^ (1 / 4 : ℝ) * x⁻¹ = x ^ (-3 / 4 : ℝ) := by
    calc x ^ (1 / 4 : ℝ) * x⁻¹ = x ^ (1 / 4 : ℝ) * x ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]
      _ = x ^ ((1 / 4 : ℝ) + -1) := (Real.rpow_add hx _ _).symm
      _ = x ^ (-3 / 4 : ℝ) := by norm_num
  rw [Fact62Explicit.ippG_eq_explicit t x hx]
  calc
    x ^ (1 / 4 : ℝ) *
        ((6 * deriv thetaFunction x + 4 * x * Fact64IPP.thetaFunction'' x +
            (1 / 4 + t ^ 2) * thetaFunction x / x) *
          Real.cos ((1 / 2) * t * Real.log x))
        = (6 * (x ^ (1 / 4 : ℝ) * deriv thetaFunction x) +
            4 * (x ^ (1 / 4 : ℝ) * x) * Fact64IPP.thetaFunction'' x +
            (1 / 4 + t ^ 2) * (x ^ (1 / 4 : ℝ) * x⁻¹) * thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x) := by
          rw [div_eq_mul_inv]
          ring
    _ = (6 * (x ^ (1 / 4 : ℝ) * deriv thetaFunction x) +
            4 * x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x +
            (1 / 4 + t ^ 2) * x ^ (-3 / 4 : ℝ) * thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x) := by
          rw [hx45, hx43]
    _ = 6 * ((x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x)) +
        4 * ((x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
          Real.cos ((1 / 2) * t * Real.log x)) +
        (1 / 4 + t ^ 2) * ((x ^ (-3 / 4 : ℝ) * thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x)) := by
          ring

lemma integrableOn_T1 (t : ℝ) :
    IntegrableOn
      (fun x : ℝ => (x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
        Real.cos ((1 / 2) * t * Real.log x)) (Set.Ioi 1) :=
  (integrableOn_rpow_mul_deriv_theta (1 / 4) (by norm_num)).mul_bdd
    (aestronglyMeasurable_cos_log ((1 / 2) * t))
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)

lemma integrableOn_T2 (t : ℝ) :
    IntegrableOn
      (fun x : ℝ => (x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
        Real.cos ((1 / 2) * t * Real.log x)) (Set.Ioi 1) :=
  (integrableOn_rpow_mul_theta'' (5 / 4) (by norm_num)).mul_bdd
    (aestronglyMeasurable_cos_log ((1 / 2) * t))
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)

lemma integrableOn_T3 (t : ℝ) :
    IntegrableOn
      (fun x : ℝ => (x ^ (-3 / 4 : ℝ) * thetaFunction x) *
        Real.cos ((1 / 2) * t * Real.log x)) (Set.Ioi 1) :=
  (integrableOn_rpow_mul_theta (-3 / 4) (by norm_num)).mul_bdd
    (aestronglyMeasurable_cos_log ((1 / 2) * t))
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)

lemma integrableOn_ippG (t : ℝ) :
    IntegrableOn (Fact62Explicit.ippG t) (Set.Ioi 1) := by
  have h1 := integrableOn_T1 t
  have h2 := integrableOn_T2 t
  have h3 := integrableOn_T3 t
  have hsum : IntegrableOn
      (fun x : ℝ =>
        6 * ((x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x)) +
        4 * ((x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
          Real.cos ((1 / 2) * t * Real.log x)) +
        (1 / 4 + t ^ 2) * ((x ^ (-3 / 4 : ℝ) * thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x))) (Set.Ioi 1) :=
    ((h1.const_mul 6).add (h2.const_mul 4)).add (h3.const_mul (1 / 4 + t ^ 2))
  refine hsum.congr_fun ?_ measurableSet_Ioi
  intro x hx
  exact (ippG_eq_sum t x (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))).symm

lemma rpow_quarter_mul (x : ℝ) (hx : 0 < x) :
    x ^ (1 / 4 : ℝ) * x = x ^ (5 / 4 : ℝ) := by
  calc x ^ (1 / 4 : ℝ) * x = x ^ (1 / 4 : ℝ) * x ^ (1 : ℝ) := by
        rw [Real.rpow_one]
    _ = x ^ ((1 / 4 : ℝ) + 1) := (Real.rpow_add hx _ _).symm
    _ = x ^ (5 / 4 : ℝ) := by norm_num

lemma abs_ippW_le (t x : ℝ) (hx : 1 ≤ x) :
    |Fact62Explicit.ippW t x| ≤
      (4 * (-deriv thetaFunction 1) + thetaFunction 1 +
        2 * |t| * thetaFunction 1) *
        (x ^ (5 / 4 : ℝ) * Real.exp (-(π * (x - 1)))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set A : ℝ := -deriv thetaFunction 1
  set B : ℝ := thetaFunction 1
  set E : ℝ := Real.exp (-(π * (x - 1)))
  have hA : 0 ≤ A := by
    have h := thetaFunction_deriv_nonpos 1 zero_lt_one
    dsimp [A]
    linarith
  have hB : 0 ≤ B := by
    dsimp [B]
    exact thetaFunction_nonneg 1
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hθ : |thetaFunction x| ≤ B * E := by
    rw [abs_of_nonneg (thetaFunction_nonneg x)]
    simpa [B, E] using thetaFunction_le_exp x hx
  have hθ' : |deriv thetaFunction x| ≤ A * E := by
    simpa [A, E] using thetaFunction_deriv_le x hx
  have hxpow_nonneg : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have hxpow_le : x ^ (1 / 4 : ℝ) ≤ x ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have ht1 : |(4 * x * deriv thetaFunction x + thetaFunction x) *
        Real.cos ((1 / 2) * t * Real.log x)| ≤ (4 * x * A + B) * E := by
    rw [abs_mul]
    calc
      |4 * x * deriv thetaFunction x + thetaFunction x| *
            |Real.cos ((1 / 2) * t * Real.log x)|
          ≤ ((4 * x * A + B) * E) * 1 := by
            apply mul_le_mul ?_ (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            calc
              |4 * x * deriv thetaFunction x + thetaFunction x|
                  ≤ |4 * x * deriv thetaFunction x| + |thetaFunction x| := abs_add_le _ _
              _ = 4 * x * |deriv thetaFunction x| + |thetaFunction x| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
                      abs_of_nonneg hx0.le]
              _ ≤ 4 * x * (A * E) + B * E := by
                    apply add_le_add
                    · exact mul_le_mul_of_nonneg_left hθ' (by positivity)
                    · exact hθ
              _ = (4 * x * A + B) * E := by ring
      _ = (4 * x * A + B) * E := mul_one _
  have ht2 : |2 * t * thetaFunction x * Real.sin ((1 / 2) * t * Real.log x)| ≤
      (2 * |t| * B) * E := by
    rw [abs_mul]
    calc
      |2 * t * thetaFunction x| * |Real.sin ((1 / 2) * t * Real.log x)|
          ≤ ((2 * |t| * B) * E) * 1 := by
            apply mul_le_mul ?_ (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            calc
              |2 * t * thetaFunction x| = 2 * |t| * |thetaFunction x| := by
                    rw [abs_mul, abs_mul,
                      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              _ ≤ 2 * |t| * (B * E) :=
                    mul_le_mul_of_nonneg_left hθ (by positivity)
              _ = (2 * |t| * B) * E := by ring
      _ = (2 * |t| * B) * E := mul_one _
  have hinner : |(4 * x * deriv thetaFunction x + thetaFunction x) *
        Real.cos ((1 / 2) * t * Real.log x) +
        2 * t * thetaFunction x * Real.sin ((1 / 2) * t * Real.log x)|
      ≤ (4 * x * A + B + 2 * |t| * B) * E := by
    calc
      |(4 * x * deriv thetaFunction x + thetaFunction x) *
            Real.cos ((1 / 2) * t * Real.log x) +
          2 * t * thetaFunction x * Real.sin ((1 / 2) * t * Real.log x)|
          ≤ |(4 * x * deriv thetaFunction x + thetaFunction x) *
              Real.cos ((1 / 2) * t * Real.log x)| +
            |2 * t * thetaFunction x * Real.sin ((1 / 2) * t * Real.log x)| :=
            abs_add_le _ _
      _ ≤ (4 * x * A + B) * E + (2 * |t| * B) * E := add_le_add ht1 ht2
      _ = (4 * x * A + B + 2 * |t| * B) * E := by ring
  rw [Fact62Explicit.ippW]
  calc
    |x ^ (1 / 4 : ℝ) *
        ((4 * x * deriv thetaFunction x + thetaFunction x) *
            Real.cos ((1 / 2) * t * Real.log x) +
          2 * t * thetaFunction x * Real.sin ((1 / 2) * t * Real.log x))|
        = x ^ (1 / 4 : ℝ) *
          |(4 * x * deriv thetaFunction x + thetaFunction x) *
              Real.cos ((1 / 2) * t * Real.log x) +
            2 * t * thetaFunction x * Real.sin ((1 / 2) * t * Real.log x)| := by
          rw [abs_mul, abs_of_nonneg hxpow_nonneg]
    _ ≤ x ^ (1 / 4 : ℝ) * ((4 * x * A + B + 2 * |t| * B) * E) :=
        mul_le_mul_of_nonneg_left hinner hxpow_nonneg
    _ = ((4 * x * A + B + 2 * |t| * B) * x ^ (1 / 4 : ℝ)) * E := by ring
    _ ≤ ((4 * A + B + 2 * |t| * B) * x ^ (5 / 4 : ℝ)) * E := by
        apply mul_le_mul_of_nonneg_right _ hE
        calc
          (4 * x * A + B + 2 * |t| * B) * x ^ (1 / 4 : ℝ)
              = 4 * A * (x ^ (1 / 4 : ℝ) * x) +
                (B + 2 * |t| * B) * x ^ (1 / 4 : ℝ) := by ring
          _ = 4 * A * x ^ (5 / 4 : ℝ) +
                (B + 2 * |t| * B) * x ^ (1 / 4 : ℝ) := by
                rw [rpow_quarter_mul x hx0]
          _ ≤ 4 * A * x ^ (5 / 4 : ℝ) +
                (B + 2 * |t| * B) * x ^ (5 / 4 : ℝ) := by
                have hX : (B + 2 * |t| * B) * x ^ (1 / 4 : ℝ) ≤
                    (B + 2 * |t| * B) * x ^ (5 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_left hxpow_le (by positivity)
                linarith
          _ = (4 * A + B + 2 * |t| * B) * x ^ (5 / 4 : ℝ) := by ring
    _ = (4 * (-deriv thetaFunction 1) + thetaFunction 1 +
          2 * |t| * thetaFunction 1) *
          (x ^ (5 / 4 : ℝ) * Real.exp (-(π * (x - 1)))) := by
        simp only [A, B, E]
        ring

lemma tendsto_rpow_five_four_exp :
    Tendsto (fun x : ℝ => x ^ (5 / 4 : ℝ) * Real.exp (-(π * (x - 1))))
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (5 / 4 : ℝ) π Real.pi_pos).const_mul (Real.exp π)
  have h' : Tendsto (fun x : ℝ =>
      Real.exp π * (x ^ (5 / 4 : ℝ) * Real.exp (-π * x))) atTop (𝓝 0) := by
    simpa using h
  refine Tendsto.congr' ?_ h'
  filter_upwards with x
  calc
    Real.exp π * (x ^ (5 / 4 : ℝ) * Real.exp (-π * x))
        = x ^ (5 / 4 : ℝ) * (Real.exp π * Real.exp (-π * x)) := by ring
    _ = x ^ (5 / 4 : ℝ) * Real.exp (π + -π * x) := by rw [← Real.exp_add]
    _ = x ^ (5 / 4 : ℝ) * Real.exp (-(π * (x - 1))) := by
        congr 1
        ring

lemma tendsto_ippW_zero (t : ℝ) :
    Tendsto (Fact62Explicit.ippW t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hg : Tendsto
      (fun x : ℝ => (4 * (-deriv thetaFunction 1) + thetaFunction 1 +
        2 * |t| * thetaFunction 1) *
        (x ^ (5 / 4 : ℝ) * Real.exp (-(π * (x - 1))))) atTop (𝓝 0) := by
    have hc := (tendsto_rpow_five_four_exp).const_mul
      (4 * (-deriv thetaFunction 1) + thetaFunction 1 + 2 * |t| * thetaFunction 1 : ℝ)
    rw [mul_zero] at hc
    exact hc
  refine squeeze_zero' (f := fun x => ‖Fact62Explicit.ippW t x‖) ?_ ?_ hg
  · exact Eventually.of_forall fun x => norm_nonneg _
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
    simpa only [Real.norm_eq_abs] using abs_ippW_le t x hx

/-- `Xi_function t` vue comme combinaison des deux intégrales `T₁` et `T₂`. -/
lemma Xi_function_eq_integral_T (t : ℝ) :
    Xi_function t =
      6 * (∫ x in Set.Ioi 1,
        (x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x)) +
      4 * (∫ x in Set.Ioi 1,
        (x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
          Real.cos ((1 / 2) * t * Real.log x)) := by
  have h1 := integrableOn_T1 t
  have h2 := integrableOn_T2 t
  have hpoint : ∀ x ∈ Set.Ioi 1,
      deriv (fun y : ℝ => y ^ (3 / 2 : ℝ) * deriv thetaFunction y) x /
          x ^ (1 / 4 : ℝ) * Real.cos ((1 / 2) * t * Real.log x) =
        (3 / 2 : ℝ) * ((x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x)) +
        (x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
          Real.cos ((1 / 2) * t * Real.log x) := by
    intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one (Set.mem_Ioi.mp hx)
    have hxq : x ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx0 _)
    have h12' : x ^ (1 / 2 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    have h32' : x ^ (3 / 2 : ℝ) = x ^ (5 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    have hd := (Fact62Explicit.hasDerivAt_rpow_mul_deriv_thetaFunction x hx0).deriv
    rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num] at hd
    rw [hd]
    field_simp [hxq]
    rw [h12', h32']
    ring
  unfold Xi_function
  change 4 * (∫ x in Set.Ioi 1,
      deriv (fun y : ℝ => y ^ (3 / 2 : ℝ) * deriv thetaFunction y) x /
        x ^ (1 / 4 : ℝ) * Real.cos ((1 / 2) * t * Real.log x)) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint]
  rw [integral_add (h1.const_mul (3 / 2)) h2, integral_const_mul]
  ring

lemma integral_ippG (t : ℝ) :
    ∫ x in Set.Ioi 1, Fact62Explicit.ippG t x = 1 / 2 := by
  have hcont : ContinuousWithinAt (Fact62Explicit.ippW t) (Set.Ici 1) 1 :=
    (Fact62Explicit.hasDerivAt_ippW t 1 zero_lt_one).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioi 1, HasDerivAt (Fact62Explicit.ippW t)
      (Fact62Explicit.ippG t x) x := fun x hx =>
    Fact62Explicit.hasDerivAt_ippW t x (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := (1 : ℝ)) (f := Fact62Explicit.ippW t)
    (f' := Fact62Explicit.ippG t) (m := 0) hcont hderiv (integrableOn_ippG t)
    (tendsto_ippW_zero t)
  rw [Fact62Explicit.ippW_one] at h
  linarith

end Fact64Bounds

