/-
# MellinBridge.lean — Borne de Mellin (Cauchy–Schwarz, Lemma 8.8)

Fichier **autonome** (n'importe que `Mathlib`) : borne de la transformée de Fourier
`x ↦ ∫ f(x) e^{2πizx} dx` d'une fonction à support compact `[-ℓ, ℓ]`, par sa norme L².
C'est le cœur « Cauchy–Schwarz » du pont de Mellin (`proof_en_article.md` §8.3, Lemma 8.8),
sous une forme **crue** (borne ponctuelle `e^{-2πvx} ≤ e^{2π|v|ℓ}`).

0 `sorry`.
-/

import Mathlib

open Real
open Complex
open MeasureTheory
open Set
open scoped Topology

namespace MellinBridge

/-- Partie réelle du facteur de phase : `Re((2πi)zx) = −2π·x·ℑz`. -/
private lemma exp_phase_re (z : ℂ) (x : ℝ) :
    ((2:ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x).re = -2 * π * x * z.im := by
  norm_num [Complex.mul_re, Complex.mul_im, Complex.I_mul_re, Complex.I_mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Norme du facteur de phase : `‖e^{(2πi)zx}‖ = e^{−2π·x·ℑz}`. -/
private lemma norm_exp_phase (z : ℂ) (x : ℝ) :
    ‖Complex.exp ((2:ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)‖ =
      Real.exp (-2 * π * z.im * x) := by
  rw [Complex.norm_exp]
  congr 1
  rw [exp_phase_re z x]
  ring

/-- Sur `[-ℓ, ℓ]` : `e^{−2π·x·ℑz} ≤ e^{2π·ℓ·|ℑz|}`. -/
private lemma exp_phase_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Icc (-ℓ) ℓ) :
    Real.exp (-2 * π * z.im * x) ≤ Real.exp (2 * π * |z.im| * ℓ) := by
  apply Real.exp_le_exp.mpr
  have hxabs : |x| ≤ ℓ := by
    rw [abs_le]
    exact Set.mem_Icc.mp hx
  have hneg : -(z.im * x) ≤ |z.im| * |x| := by
    simpa [abs_mul] using neg_le_abs (z.im * x)
  have hle : |z.im| * |x| ≤ |z.im| * ℓ := mul_le_mul_of_nonneg_left hxabs (abs_nonneg z.im)
  have htrans : -(z.im * x) ≤ |z.im| * ℓ := le_trans hneg hle
  have hnonneg : 0 ≤ 2 * π := by positivity
  nlinarith

/-
## Borne de Mellin (Cauchy–Schwarz, version crue) — PROUVÉ (0 `sorry`)

    ‖∫_{[-ℓ,ℓ]} f(x)·e^{2πizx} dx‖ ≤ (∫_{[-ℓ,ℓ]} f²)^{1/2} · √(2ℓ) · e^{2πℓ|ℑz|}

Structure de la preuve :

1. `‖∫ F‖ ≤ ∫ ‖F‖` (MeasureTheory.norm_integral_le_integral_norm) ;
2. `‖F x‖ = |f x|·e^{−2π·x·ℑz}` (via `norm_exp_phase` ci-dessus) ;
3. **Hölder/Cauchy–Schwarz** : `∫ |f|·g ≤ (∫|f|²)^{1/2}·(∫g²)^{1/2}` avec `g = e^{−2πvx}`,
   via `MeasureTheory.integral_mul_norm_le_Lp_mul_Lq` (p = q = 2, `HolderConjugate 2 2`) ;
4. `(∫ g²)^{1/2} ≤ √(2ℓ)·e^{2πℓ|v|}` : borne ponctuelle `g ≤ e^{2πℓ|v|}` sur `[-ℓ,ℓ]`
   + `volume (Icc (-ℓ) ℓ) = 2ℓ` (`Real.volume_Icc` + `ENNReal.toReal_ofReal`)
   + monotonie `Real.rpow_le_rpow` + `Real.sqrt_mul` + `Real.sqrt_sq_eq_abs`.
-/

/-- **Borne de Mellin (Cauchy–Schwarz, version crue).** Pour `f` intégrable et de carré intégrable
sur `[-ℓ, ℓ]` (`ℓ ≥ 0`), la transformée de Fourier est bornée par `‖f‖₂ · √(2ℓ) · e^{2πℓ|ℑz|}`. -/
theorem fourier_norm_bound_of_support {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (f : ℝ → ℝ) (z : ℂ)
    (hf₁ : IntegrableOn f (Set.Icc (-ℓ) ℓ))
    (hf₂ : MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Icc (-ℓ) ℓ))) :
    ‖∫ x in Set.Icc (-ℓ) ℓ, Complex.ofReal (f x) *
      Complex.exp ((2:ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂volume‖ ≤
      (∫ x in Set.Icc (-ℓ) ℓ, (f x)^2 ∂volume)^((1:ℝ)/2) *
        Real.sqrt (2 * ℓ) * Real.exp (2 * π * |z.im| * ℓ) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (-ℓ) ℓ)
  let F : ℝ → ℂ := fun x => Complex.ofReal (f x) *
    Complex.exp ((2:ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)
  have hF_int : Integrable F μ := by
    have hfC : Integrable (fun x => Complex.ofReal (f x)) μ := Complex.ofRealCLM.integrable_comp hf₁
    have hE_meas : AEStronglyMeasurable
        (fun x => Complex.exp ((2:ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)) μ :=
      (by fun_prop : Continuous
        (fun x => Complex.exp ((2:ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x))).aestronglyMeasurable
    have hb : ∀ᵐ x ∂μ, ‖Complex.exp ((2:ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)‖ ≤
        Real.exp (2 * π * |z.im| * ℓ) := by
      filter_upwards [ae_restrict_mem (s := (Set.Icc (-ℓ) ℓ : Set ℝ)) (measurableSet_Icc (a := -ℓ) (b := ℓ))] with x hx
      rw [norm_exp_phase]
      exact exp_phase_le hℓ z hx
    exact (hfC.bdd_mul hE_meas hb).congr (by filter_upwards with x; ring)
  have hnorm := MeasureTheory.norm_integral_le_integral_norm (μ := μ) (f := F)
  have hpt : ∀ x, ‖F x‖ = |f x| * Real.exp (-2 * π * z.im * x) := by
    intro x
    dsimp [F]
    rw [Complex.norm_mul]
    simp [norm_exp_phase, Real.norm_eq_abs]
  let g : ℝ → ℝ := fun x => Real.exp (-2 * π * z.im * x)
  have hg₂ : MemLp g (ENNReal.ofReal 2) μ :=
    MemLp.of_bound (by fun_prop : Continuous g).aestronglyMeasurable
      (Real.exp (2 * π * |z.im| * ℓ)) (by
        filter_upwards [ae_restrict_mem (s := (Set.Icc (-ℓ) ℓ : Set ℝ)) (measurableSet_Icc (a := -ℓ) (b := ℓ))] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact exp_phase_le hℓ z hx)
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (p := 2) (q := 2)
    (by constructor <;> norm_num : (2:ℝ).HolderConjugate 2) hf₂ hg₂
  have hvol : (volume : Measure ℝ) (Set.Icc (-ℓ) ℓ) = ENNReal.ofReal (2 * ℓ) := by
    rw [Real.volume_Icc]
    congr 1
    linarith
  have hreal : (volume : Measure ℝ).real (Set.Icc (-ℓ) ℓ) = 2 * ℓ := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * ℓ)]
  have hg_sq_bound : (∫ x, ‖g x‖^2 ∂μ)^((1:ℝ)/2) ≤ Real.sqrt (2 * ℓ) * Real.exp (2 * π * |z.im| * ℓ) := by
    let C : ℝ := Real.exp (2 * π * |z.im| * ℓ)
    have hg_le : ∀ᵐ x ∂μ, (g x)^2 ≤ C^2 := by
      filter_upwards [ae_restrict_mem (s := (Set.Icc (-ℓ) ℓ : Set ℝ)) (measurableSet_Icc (a := -ℓ) (b := ℓ))] with x hx
      dsimp [g, C]
      have hle := exp_phase_le hℓ z hx
      have hC : 0 ≤ Real.exp (2 * π * |z.im| * ℓ) := Real.exp_nonneg _
      have habs : |Real.exp (-2 * π * z.im * x)| ≤ |Real.exp (2 * π * |z.im| * ℓ)| := by
        rw [abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hC]
        exact hle
      exact sq_le_sq.mpr habs
    have hg_sq_int : Integrable (fun x => (g x)^2) μ :=
      (by fun_prop : Continuous (fun x => (g x)^2)).integrableOn_Icc
    have hmono := MeasureTheory.integral_mono_ae (μ := μ)
      (f := fun x => (g x)^2) (g := fun _ => C^2) hg_sq_int (integrable_const (C^2)) hg_le
    have hconst : (∫ x, C^2 ∂μ) = (2 * ℓ) * C^2 := by
      calc
        (∫ x, C^2 ∂μ) = ∫ x in Set.Icc (-ℓ) ℓ, C^2 ∂volume := by simp [μ]
        _ = (volume : Measure ℝ).real (Set.Icc (-ℓ) ℓ) • (C^2) := by
            simpa using (MeasureTheory.setIntegral_const (s := Set.Icc (-ℓ) ℓ) (c := C^2) : ∫ x in Set.Icc (-ℓ) ℓ, C^2 ∂volume = (volume : Measure ℝ).real (Set.Icc (-ℓ) ℓ) • (C^2))
        _ = (2 * ℓ) • (C^2) := by rw [hreal]
        _ = (2 * ℓ) * C^2 := by simp
    have hmain : (∫ x, (g x)^2 ∂μ) ≤ (2 * ℓ) * C^2 := by
      simpa [hconst] using hmono
    have hsqrt : ((2 * ℓ) * C^2)^((1:ℝ)/2) = Real.sqrt (2 * ℓ) * C := by
      rw [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_mul (by linarith : 0 ≤ 2 * ℓ) (C^2)]
      rw [Real.sqrt_sq_eq_abs]
      rw [abs_of_nonneg (by dsimp [C]; exact Real.exp_nonneg _)]
    calc
      (∫ x, ‖g x‖^2 ∂μ)^((1:ℝ)/2) = (∫ x, (g x)^2 ∂μ)^((1:ℝ)/2) := by
          congr 1
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          have hg_nonneg : 0 ≤ g x := by
            dsimp [g]
            positivity
          rw [Real.norm_eq_abs, abs_of_nonneg hg_nonneg]
      _ ≤ ((2 * ℓ) * C^2)^((1:ℝ)/2) := by
        apply Real.rpow_le_rpow (by positivity) hmain (by norm_num : 0 ≤ (1:ℝ)/2)
      _ = Real.sqrt (2 * ℓ) * C := hsqrt
      _ = Real.sqrt (2 * ℓ) * Real.exp (2 * π * |z.im| * ℓ) := by dsimp [C]
  calc
    ‖∫ x in Set.Icc (-ℓ) ℓ, Complex.ofReal (f x) *
      Complex.exp ((2:ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂volume‖
        ≤ ∫ x, ‖F x‖ ∂μ := by simpa [μ, F] using hnorm
    _ = ∫ x, |f x| * g x ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with x
        simp [g, hpt]
    _ ≤ (∫ x, ‖f x‖^2 ∂μ)^((1:ℝ)/2) * (∫ x, ‖g x‖^2 ∂μ)^((1:ℝ)/2) := by
        have heq : (∫ x, |f x| * g x ∂μ) = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with x
          have hg_nonneg : 0 ≤ g x := by
            dsimp [g]
            positivity
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg_nonneg]
        rw [heq]
        simpa [Real.rpow_natCast] using hholder
    _ ≤ (∫ x, ‖f x‖^2 ∂μ)^((1:ℝ)/2) * (Real.sqrt (2 * ℓ) * Real.exp (2 * π * |z.im| * ℓ)) := by
        exact mul_le_mul_of_nonneg_left hg_sq_bound (by positivity)
    _ = (∫ x in Set.Icc (-ℓ) ℓ, (f x)^2 ∂volume)^((1:ℝ)/2) * Real.sqrt (2 * ℓ) * Real.exp (2 * π * |z.im| * ℓ) := by
        simp [μ, Real.norm_eq_abs, sq_abs]
        ring

end MellinBridge
