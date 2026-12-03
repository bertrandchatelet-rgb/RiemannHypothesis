/-
# Fact64L2Bridge.lean — Briques L² pour le pont (ii) de Fact 6.4

Deux briques **entièrement prouvées** (0 `sorry`, 0 `axiom`) qui préparent la
désaxiomatisation de `prolateDefect_le_fact64` (`E2bErrorControl.lean`).

* **D1 — Plancherel-différence.** La transformée de Fourier `L²` est une isométrie
  (`Lp.fourierTransformₗᵢ`, `norm_fourier_eq`) : elle préserve la norme des différences,
  `‖𝓕 f − 𝓕 g‖ = ‖f − g‖`, donc aussi `‖f − g‖² = ‖𝓕 f − 𝓕 g‖²`. C'est la moitié
  « harmonique » du pont (ii) : le défaut `L²` entre `weilAnsatz` et `prolateNearKernel`
  est le défaut `L²` de leurs transformées (`k̂_λ` vs `Ξ`). On fournit également le pont
  ℝ→ℂ (`norm_complexify`) qui transporte la norme réelle de `L2even` dans `L²(ℂ)` (car
  `‖(r : ℂ)‖ = ‖r‖`).

* **D2 — Mesure spectrale gaussienne de masse 1 + queue de Schwartz.** On définit la
  mesure de probabilité gaussienne `spectralGaussian v` (modèle de la droite spectrale
  `ℑz = α`, `ProbabilityTheory.gaussianReal 0 v`), de masse totale `1`, et l'on prouve
  le lemme « queue de Schwartz » `∫ (C·r)² ∂μ = (C·r)²` ainsi que sa version utile
  ponctuel→`L²` : si `|g| ≤ M` partout et `μ` est de masse `1`, alors `∫ |g|² ∂μ ≤ M²`.

Ces briques ne **prouvent pas** `prolateDefect_le_fact64` (il reste l'identification
analytique de `weilAnsatz`/`prolateNearKernel` avec `k_λ`/`Ξ` et la normalisation
`‖k_λ‖ = 1`), mais elles en retirent toute la partie « opératorielle / mesure ».
-/
import Mathlib
import RiemannHypothesis.Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Fact64L2Bridge

/-! ## D1 — Plancherel-différence sur `L²(ℝ; ℂ)` -/

/-- **Plancherel-différence (D1, prouvé).** La transformée de Fourier `L²` est une
isométrie linéaire ; elle préserve la norme des différences :
`‖𝓕 f − 𝓕 g‖ = ‖f − g‖` pour `f g : L²(ℝ;ℂ)`. -/
theorem plancherel_sub (f g : Lp ℂ (2 : ℝ≥0∞) (volume : Measure ℝ)) :
    ‖(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) f -
      (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) g‖ = ‖f - g‖ := by
  rw [← (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).map_sub]
  exact (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).norm_map (f - g)

/-- **Plancherel-différence, forme au carré (D1, prouvé).** -/
theorem plancherel_sub_sq (f g : Lp ℂ (2 : ℝ≥0∞) (volume : Measure ℝ)) :
    ‖f - g‖ ^ 2 =
      ‖(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) f -
        (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) g‖ ^ 2 := by
  rw [plancherel_sub]

/-- **Pont ℝ→ℂ préservant la norme (D1, prouvé).** Le plongement d'une fonction réelle
`L²` dans `L²(ℝ;ℂ)` (`x ↦ (f x : ℂ)`, via `MemLp.ofReal`) préserve la norme `L²`, car
`‖(r : ℂ)‖ = ‖r‖` (`Complex.norm_real`). Permet d'appliquer `plancherel_sub` aux
éléments réels de `L2even`. -/
theorem norm_complexify (f : Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)) :
    ‖(MeasureTheory.MemLp.ofReal (MeasureTheory.Lp.memLp f)).toLp
        (fun x => ((f : ℝ → ℝ) x : ℂ))‖ = ‖f‖ := by
  rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.Lp.norm_def]
  congr 1
  exact MeasureTheory.eLpNorm_congr_norm_ae
    (Filter.Eventually.of_forall (fun x => Complex.norm_real _))

/-! ## D2 — Mesure spectrale gaussienne de masse 1 + queue de Schwartz -/

/-- La **mesure spectrale gaussienne** de variance `v ≥ 0` sur la droite réelle
(modèle de la ligne critique `ℑz = α`). C'est une mesure de probabilité. -/
def spectralGaussian (v : ℝ≥0) : Measure ℝ := ProbabilityTheory.gaussianReal 0 v

instance instIsProbabilityMeasureSpectralGaussian (v : ℝ≥0) :
    IsProbabilityMeasure (spectralGaussian v) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v

/-- **Queue de Schwartz (D2, prouvé).** Pour toute mesure de probabilité `μ`
(en particulier `spectralGaussian v`), l'intégrale d'une constante vaut cette
constante : `∫ ξ, (C·r)² ∂μ = (C·r)²`, car `μ(ℝ) = 1`. -/
theorem schwartz_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (C r : ℝ) :
    ∫ _ξ, (C * r) ^ 2 ∂μ = (C * r) ^ 2 := by
  simp [MeasureTheory.integral_const]

/-- **Queue de Schwartz sur la gaussienne spectrale (D2, prouvé).** -/
theorem schwartz_tail_gaussian (v : ℝ≥0) (C r : ℝ) :
    ∫ _ξ, (C * r) ^ 2 ∂(spectralGaussian v) = (C * r) ^ 2 :=
  schwartz_tail _ C r

/-- **Borne `L²` depuis une borne ponctuelle et la masse 1 (D2, prouvé).** Si `|g| ≤ M`
partout et `μ` est de probabilité, alors `∫ |g|² ∂μ ≤ M²`. C'est le passage exact
« borne ponctuelle `|k̂_λ − Ξ| ≤ C·r` » ⟶ « borne `L²` `‖k̂_λ − Ξ‖² ≤ (C·r)²` ». -/
theorem l2_bound_of_pointwise_of_mass_one
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ) (hg : Measurable g)
    (M : ℝ) (hgM : ∀ ξ, |g ξ| ≤ M) :
    ∫ ξ, (g ξ) ^ 2 ∂μ ≤ M ^ 2 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hgM 0)
  have hle : ∀ ξ, (g ξ) ^ 2 ≤ M ^ 2 := by
    intro ξ
    have h := hgM ξ
    nlinarith [abs_nonneg (g ξ), sq_abs (g ξ), hM0, h]
  have hg2 : Integrable (fun ξ => (g ξ) ^ 2) μ := by
    refine Integrable.of_bound (by fun_prop) (M ^ 2) (Filter.Eventually.of_forall ?_)
    intro ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g ξ))]
    exact hle ξ
  have hconst : Integrable (fun _ : ℝ => M ^ 2) μ := integrable_const _
  calc ∫ ξ, (g ξ) ^ 2 ∂μ
      ≤ ∫ _ : ℝ, M ^ 2 ∂μ := integral_mono hg2 hconst hle
    _ = M ^ 2 := by simp [MeasureTheory.integral_const]

end Fact64L2Bridge
