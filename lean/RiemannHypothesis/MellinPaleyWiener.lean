/-
# MellinPaleyWiener.lean — le pont Mellin–Paley–Wiener (Stage 3)

Stage 3 du plan « prouver `theta_hat_converges_Xi` » : la **bornitude locale** de la
transformée de Fourier d'une fonction à support compact. C'est le maillon analytique
élémentaire qui convertit une borne `L¹` sur `η` en une borne **ponctuelle** sur `η̂(z)`,
uniforme en hauteur dans la bande `|ℑz| < 1/2` :

    ‖η̂(z)‖ ≤ ‖η‖₁ · e^{π |ℑz| L}   (η supportée dans [−L/2, L/2])

Tout est **prouvé (0 `sorry`)**, sans axiome : le module du noyau `e^{2π i z x}` est
`e^{-2π (ℑz) x}` (`Complex.norm_exp`), puis inégalité triangulaire de l'intégrale
(`norm_integral_le_integral_norm`). On fournit aussi la **séparation de bande** pour un
compact : `K` compact dans `{|ℑz| < 1/2}` ⟹ `∃ δ > 0, K ⊆ {|ℑz| ≤ 1/2 − δ}`.
-/

import Mathlib

open Real
open Complex
open MeasureTheory
open Set
open scoped Topology

namespace MellinPaleyWiener

/-! ### 1. Noyau de Fourier : module exact et borne sur un intervalle -/

/-- **Module exact du noyau de Fourier.** `‖e^{2π i z x}‖ = e^{-2π (ℑz) x}`. -/
lemma cexp_fourier_norm_eq (z : ℂ) (x : ℝ) :
    ‖Complex.exp ((2 : ℂ) * Complex.ofReal (π : ℝ) * Complex.I * z * Complex.ofReal x)‖ =
      Real.exp (-(2 * π) * z.im * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- **Borne du noyau sur l'intervalle.** Pour `|x| ≤ L/2` (avec `0 ≤ L`) :
`‖e^{2π i z x}‖ ≤ e^{π |ℑz| L}`. -/
lemma cexp_fourier_norm_le (z : ℂ) (x : ℝ) (L : ℝ) (_hL : 0 ≤ L) (hx : |x| ≤ L / 2) :
    ‖Complex.exp ((2 : ℂ) * Complex.ofReal (π : ℝ) * Complex.I * z * Complex.ofReal x)‖ ≤
      Real.exp (π * |z.im| * L) := by
  rw [cexp_fourier_norm_eq]
  apply Real.exp_le_exp.mpr
  have h1 : -(2 * π) * z.im * x ≤ 2 * π * |z.im| * |x| := by
    have hle := neg_le_abs ((2 * π) * z.im * x)
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < (2 : ℝ) * π by positivity)] at hle
    linarith
  have h2 : 2 * π * |z.im| * |x| ≤ π * |z.im| * L := by
    have hmul : 0 ≤ 2 * π * |z.im| := mul_nonneg (by positivity : 0 ≤ 2 * π) (abs_nonneg z.im)
    have hxL := mul_le_mul_of_nonneg_left hx hmul
    calc
      2 * π * |z.im| * |x| ≤ 2 * π * |z.im| * (L / 2) := hxL
      _ = π * |z.im| * L := by ring
  linarith

/-! ### 2. Le pont Mellin–Paley–Wiener (borne L¹ de la transformée) -/

/-- **Borne L¹ (pont Mellin–Paley–Wiener).** La transformée de Fourier sur `[−L/2, L/2]`
est bornée par la norme `L¹` de `η` fois `e^{π |ℑz| L}` :

    ‖∫ η(x) e^{2π i z x} dx‖ ≤ (∫ |η|) · e^{π |ℑz| L}.

C'est la « bornitude locale » du Stage 3 : une borne intégrale sur `η` se transporte en
une borne ponctuelle sur `η̂`, uniforme en `z` à `ℑz` fixé. -/
theorem fourier_integral_norm_le (η : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (z : ℂ)
    (hη_meas : AEStronglyMeasurable η volume)
    (hη : IntegrableOn (fun x : ℝ => |η x|) (Set.Icc (-L / 2) (L / 2)) volume) :
    ‖∫ x in Set.Icc (-L / 2) (L / 2),
      Complex.ofReal (η x) *
        Complex.exp ((2 : ℂ) * Complex.ofReal (π : ℝ) * Complex.I * z * Complex.ofReal x) ∂ volume‖ ≤
      (∫ x in Set.Icc (-L / 2) (L / 2), |η x| ∂ volume) * Real.exp (π * |z.im| * L) := by
  let s : Set ℝ := Set.Icc (-L / 2) (L / 2)
  let c : ℝ := Real.exp (π * |z.im| * L)
  let f : ℝ → ℂ := fun x => Complex.ofReal (η x) *
    Complex.exp ((2 : ℂ) * Complex.ofReal (π : ℝ) * Complex.I * z * Complex.ofReal x)
  -- (1) norme de l'intégrale ≤ intégrale de la norme (aucune intégrabilité requise).
  have hnorm : ‖∫ x in s, f x ∂ volume‖ ≤ ∫ x in s, ‖f x‖ ∂ volume := by
    calc
      ‖∫ x in s, f x ∂ volume‖ = ‖∫ x : ℝ, s.indicator f x ∂ volume‖ := by
          rw [integral_indicator (measurableSet_Icc : MeasurableSet s)]
      _ ≤ ∫ x : ℝ, ‖s.indicator f x‖ ∂ volume :=
          norm_integral_le_integral_norm (μ := volume) (f := fun x : ℝ => s.indicator f x)
      _ = ∫ x : ℝ, s.indicator (fun x : ℝ => ‖f x‖) x ∂ volume := by
          congr 1
          funext x
          exact norm_indicator_eq_indicator_norm f x
      _ = ∫ x in s, ‖f x‖ ∂ volume := by
          rw [integral_indicator (measurableSet_Icc : MeasurableSet s)]
  -- (2) borne ponctuelle de ‖f x‖.
  have hpoint : ∀ x ∈ s, ‖f x‖ ≤ |η x| * c := by
    intro x hx
    dsimp [f, c]
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hxL : |x| ≤ L / 2 := by
      rw [mem_Icc] at hx
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact mul_le_mul_of_nonneg_left (cexp_fourier_norm_le z x L hL hxL) (abs_nonneg (η x))
  -- (3) intégrabilités, puis monotonie de l'intégrale.
  have hg_int : IntegrableOn (fun x : ℝ => |η x| * c) s volume := hη.mul_const c
  have hf_meas : AEStronglyMeasurable (fun x : ℝ => ‖f x‖) volume := by
    have hg_cont : Continuous (fun x : ℝ =>
        Complex.exp ((2 : ℂ) * Complex.ofReal (π : ℝ) * Complex.I * z * Complex.ofReal x)) := by
      fun_prop
    have hgn : AEStronglyMeasurable (fun x : ℝ =>
        ‖Complex.exp ((2 : ℂ) * Complex.ofReal (π : ℝ) * Complex.I * z * Complex.ofReal x)‖) volume :=
      hg_cont.norm.aestronglyMeasurable
    have hηn : AEStronglyMeasurable (fun x : ℝ => |η x|) volume := by
      simpa [Real.norm_eq_abs] using hη_meas.norm
    have hmul : AEStronglyMeasurable ((fun x : ℝ => |η x|) *
        (fun x : ℝ => ‖Complex.exp ((2 : ℂ) * Complex.ofReal (π : ℝ) * Complex.I * z * Complex.ofReal x)‖)) volume :=
      hηn.mul hgn
    refine hmul.congr (Filter.Eventually.of_forall fun x => by
      simp [f, Complex.norm_real, Real.norm_eq_abs])
  have hf_int : IntegrableOn (fun x : ℝ => ‖f x‖) s volume := by
    refine Integrable.mono_nonneg (μ := volume.restrict s) hg_int hf_meas.restrict ?_ ?_
    · filter_upwards with x
      exact norm_nonneg _
    · rw [ae_restrict_iff' (measurableSet_Icc : MeasurableSet s)]
      filter_upwards with x hx
      exact hpoint x hx
  have hmono : ∫ x in s, ‖f x‖ ∂ volume ≤ ∫ x in s, |η x| * c ∂ volume := by
    exact setIntegral_mono_on hf_int hg_int measurableSet_Icc hpoint
  calc
    ‖∫ x in Set.Icc (-L / 2) (L / 2),
      Complex.ofReal (η x) *
        Complex.exp ((2 : ℂ) * Complex.ofReal (π : ℝ) * Complex.I * z * Complex.ofReal x) ∂ volume‖
        = ‖∫ x in s, f x ∂ volume‖ := by rfl
    _   ≤ ∫ x in s, ‖f x‖ ∂ volume := hnorm
    _   ≤ ∫ x in s, |η x| * c ∂ volume := hmono
    _   = (∫ x in s, |η x| ∂ volume) * c := by rw [integral_mul_const]



/-! ### 3. Séparation de bande pour un compact -/

/-- **Séparation de bande.** Tout compact `K ⊆ {|ℑz| < 1/2}` est en fait contenu dans une
sous-bande fermée `{|ℑz| ≤ 1/2 − δ}` pour un `δ > 0` : la fonction continue `z ↦ 1/2 − |ℑz|`
atteint son minimum (strictement positif) sur `K`. C'est l'uniformité en hauteur du Stage 3. -/
theorem exists_strip_margin_of_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_strip : ∀ z ∈ K, |z.im| < 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, |z.im| ≤ 1 / 2 - δ := by
  by_cases hne : K.Nonempty
  · let f : ℂ → ℝ := fun z => 1 / 2 - |z.im|
    have hf_cont : ContinuousOn f K := by
      exact (continuous_const.sub (continuous_abs.comp continuous_im)).continuousOn
    rcases hK.exists_isMinOn hne hf_cont with ⟨z₀, hz₀_mem, hmin⟩
    refine ⟨f z₀, ?_, ?_⟩
    · have hz₀_im : |z₀.im| < 1 / 2 := hK_strip z₀ hz₀_mem
      dsimp [f]
      linarith
    · intro z hz
      have hle := hmin hz
      dsimp [f] at hle ⊢
      linarith
  · refine ⟨1 / 4, by norm_num, ?_⟩
    intro z hz
    exact (hne ⟨z, hz⟩).elim

/-! ### 4. Séparation de demi-bandes (haute / basse) pour un compact -/

/-- **Séparation de demi-bande supérieure.** Un compact `K ⊆ {0 ≤ z.im < 1/2}` est contenu dans
une sous-demi-bande fermée `{0 ≤ z.im ≤ β}` pour un `β < 1/2` : la fonction continue `z ↦ z.im`
atteint son maximum sur `K`. Version « demi-bande haute » de `exists_strip_margin_of_compact`. -/
theorem exists_upper_strip_margin_of_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_upper : ∀ z ∈ K, 0 ≤ z.im) (hK_strip : ∀ z ∈ K, z.im < 1 / 2) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 / 2 ∧ ∀ z ∈ K, z.im ≤ β := by
  by_cases hne : K.Nonempty
  · rcases hK.exists_isMaxOn hne continuous_im.continuousOn with ⟨z₀, hz₀, hmax⟩
    refine ⟨z₀.im, hK_upper z₀ hz₀, hK_strip z₀ hz₀, ?_⟩
    intro z hz
    exact hmax hz
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    intro z hz
    exact (hne ⟨z, hz⟩).elim

/-- **Séparation de demi-bande inférieure.** Un compact `K ⊆ {−1/2 < z.im ≤ 0}` est contenu dans
une sous-demi-bande fermée `{−β ≤ z.im ≤ 0}` pour un `β < 1/2` : la fonction continue `z ↦ z.im`
atteint son minimum sur `K`. Version « demi-bande basse ». -/
theorem exists_lower_strip_margin_of_compact {K : Set ℂ} (hK : IsCompact K)
    (hK_lower : ∀ z ∈ K, z.im ≤ 0) (hK_strip : ∀ z ∈ K, -(1 / 2) < z.im) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 / 2 ∧ ∀ z ∈ K, -β ≤ z.im := by
  by_cases hne : K.Nonempty
  · rcases hK.exists_isMinOn hne continuous_im.continuousOn with ⟨z₀, hz₀, hmin⟩
    refine ⟨-z₀.im, ?_, ?_, ?_⟩
    · have h := hK_lower z₀ hz₀
      linarith
    · have h := hK_strip z₀ hz₀
      linarith
    · intro z hz
      have hle := hmin hz
      simpa [neg_neg] using hle
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    intro z hz
    exact (hne ⟨z, hz⟩).elim

end MellinPaleyWiener
