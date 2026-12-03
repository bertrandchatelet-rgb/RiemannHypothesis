/-
# ThetaHatCompact.lean — raccordement compact (demi-bande haute) du Stage 4

Dernier maillon du Stage 4 : passer de la convergence **sur les sous-bandes**
(`ThetaHatConvergence.theta_hat_converges_Xi_derived`, demi-bande haute `{0 ≤ ℑz ≤ β}`) à la
convergence **sur un compact arbitraire de la demi-bande haute** `{0 ≤ ℑz < 1/2}`.

- `theta_hat_converges_Xi_on_real_derived` : `θ̂_λ → Xi_complex` uniformément sur l'axe réel,
  **dérivé** (0 `sorry`) des axiomes documentés (`fact64Constant_uniform`, `excess_nonneg`),
  via la borne d'assemblage λ-dépendante `e3_assembly_bound_real_axis`.
- `theta_hat_converges_Xi_on_compact_upper` : pour `K` compact dans `{0 ≤ ℑz < 1/2}`, on extrait
  la marge `β < 1/2` (`MellinPaleyWiener.exists_upper_strip_margin_of_compact`) ; si `β > 0` on
  applique `theta_hat_converges_Xi_derived`, si `β = 0` (K sur l'axe réel) on applique la version
  réelle dérivée.

Tout est **prouvé (0 `sorry`)** ; les seules dépendances sont les axiomes documentés de
`ThetaHatConvergence.lean`. La demi-bande basse s'obtient par parité (θ̂_λ et Ξ paires), pas encore
formalisée ici.
-/
import RiemannHypothesis.ThetaHatConvergence
import RiemannHypothesis.MellinPaleyWiener
import RiemannHypothesis.Parity

open Filter Set
open ThetaHatConvergence
open MellinPaleyWiener
open scoped Topology

namespace ThetaHatCompact

/-- **Théorème (axe réel, dérivé — 0 `sorry`).** `θ̂_λ → Xi_complex` uniformément sur l'axe réel
`{z | z.im = 0}`, dérivé des axiomes documentés : l'excès `excess → 0`
(`excess_tendsto_zero`, `α = 1/4`), la positivité éventuelle de l'excès (`excess_nonneg`), et la
borne d'assemblage λ-dépendante `e3_assembly_bound_real_axis`, injectés dans
`theta_hat_converges_Xi_on_real`. -/
theorem theta_hat_converges_Xi_on_real_derived :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop {z : ℂ | z.im = 0} := by
  rcases fact64Constant_uniform with ⟨M, hM, hfact⟩
  have hexc : Tendsto (fun lam : ℝ => excess lam) atTop (nhds 0) :=
    excess_tendsto_zero (1 / 4) (by norm_num) (by norm_num) M hM hfact excess_nonneg
  have hexc_nonneg_eventual : ∀ᶠ lam in atTop, 0 ≤ excess lam := by
    filter_upwards [Filter.eventually_gt_atTop 1] with lam hlam
    exact excess_nonneg lam hlam
  rcases e3_assembly_bound_real_axis M hM hfact hexc hexc_nonneg_eventual with ⟨δ, hδ, hb⟩
  exact theta_hat_converges_Xi_on_real δ hδ hb

/-- **Théorème (compact de la demi-bande haute — 0 `sorry`).** Pour `K` compact dans
`{0 ≤ ℑz < 1/2}`, `θ̂_λ → Xi_complex` uniformément sur `K`. Preuve : la marge `β` de
`exists_upper_strip_margin_of_compact` (avec `K ⊆ {0 ≤ ℑz ≤ β}`, `β < 1/2`) ; si `β > 0`,
`theta_hat_converges_Xi_derived β` ; si `β = 0`, `K ⊆ {ℑz = 0}` et la version réelle dérivée. -/
theorem theta_hat_converges_Xi_on_compact_upper (K : Set ℂ) (hK : IsCompact K)
    (hK_upper : ∀ z ∈ K, 0 ≤ z.im) (hK_strip : ∀ z ∈ K, z.im < 1 / 2) :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop K := by
  rcases exists_upper_strip_margin_of_compact hK hK_upper hK_strip with ⟨β, hβ0, hβ1, hK_sub⟩
  by_cases hβpos : 0 < β
  · have hconv := theta_hat_converges_Xi_derived β hβpos hβ1
    exact hconv.mono (fun z hz => ⟨hK_upper z hz, hK_sub z hz⟩)
  · have hK_real : K ⊆ {z : ℂ | z.im = 0} := by
      intro z hz
      have hle := hK_sub z hz
      have hge := hK_upper z hz
      have hβle : β ≤ 0 := not_lt.mp hβpos
      exact le_antisymm (le_trans hle hβle) hge
    exact (theta_hat_converges_Xi_on_real_derived).mono hK_real

/-- **Théorème (compact de la demi-bande basse — 0 `sorry`).** Par réflexion `z ↦ −z` et parité
(`Parity.theta_hat_even`, `Parity.Xi_complex_even`), la convergence sur la demi-bande basse se
déduit de la convergence sur la demi-bande haute appliquée au compact réfléchi. -/
theorem theta_hat_converges_Xi_on_compact_lower (K : Set ℂ) (hK : IsCompact K)
    (hK_lower : ∀ z ∈ K, z.im ≤ 0) (hK_strip : ∀ z ∈ K, -(1 / 2) < z.im) :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop K := by
  let K' : Set ℂ := (fun z : ℂ => -z) '' K
  have hK'_compact : IsCompact K' := hK.image (by fun_prop : Continuous (fun z : ℂ => -z))
  have hK'_upper : ∀ z ∈ K', 0 ≤ z.im := by
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    have h : w.im ≤ 0 := hK_lower w hw
    rw [Complex.neg_im]
    linarith
  have hK'_strip : ∀ z ∈ K', z.im < 1 / 2 := by
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    have h : -(1 / 2) < w.im := hK_strip w hw
    rw [Complex.neg_im]
    linarith
  have hconv' : TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop K' :=
    theta_hat_converges_Xi_on_compact_upper K' hK'_compact hK'_upper hK'_strip
  rw [Metric.tendstoUniformlyOn_iff] at hconv' ⊢
  intro ε hε
  have hε' := hconv' ε hε
  filter_upwards [hε'] with lam hlam
  intro z hz
  have hneg : -z ∈ K' := by
    dsimp [K']
    exact ⟨z, hz, rfl⟩
  have hd : dist (Xi_complex (-z)) (theta_hat lam (-z)) < ε := hlam (-z) hneg
  simpa [Parity.theta_hat_even lam z, Parity.Xi_complex_even z] using hd

/-- **Théorème (compact quelconque de la bande — 0 `sorry`, remplace l'axiome `theta_hat_converges_Xi`).**
Pour tout compact `K ⊆ {|ℑz| < 1/2}`, `θ̂_λ → Xi_complex` uniformément sur `K`. Preuve : on scinde
`K` en demi-bande haute `Kpos = K ∩ {0 ≤ ℑz}` et demi-bande basse `Kneg = K ∩ {ℑz ≤ 0}`, on applique
le théorème haut à `Kpos` et le théorème bas (parité) à `Kneg`, puis on recolle sur l'union `K = Kpos ∪ Kneg`. -/
theorem theta_hat_converges_Xi_proved (K : Set ℂ) (hK : IsCompact K)
    (hK_strip : ∀ z ∈ K, |z.im| < 1 / 2) :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop K := by
  let Kpos : Set ℂ := {z | z ∈ K ∧ 0 ≤ z.im}
  let Kneg : Set ℂ := {z | z ∈ K ∧ z.im ≤ 0}
  have hKpos_compact : IsCompact Kpos :=
    hK.inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKneg_compact : IsCompact Kneg :=
    hK.inter_right (isClosed_le Complex.continuous_im continuous_const)
  have hKpos_upper : ∀ z ∈ Kpos, 0 ≤ z.im := by intro z hz; exact hz.2
  have hKpos_strip : ∀ z ∈ Kpos, z.im < 1 / 2 := by
    intro z hz
    exact (abs_lt.mp (hK_strip z hz.1)).2
  have hKneg_lower : ∀ z ∈ Kneg, z.im ≤ 0 := by intro z hz; exact hz.2
  have hKneg_strip : ∀ z ∈ Kneg, -(1 / 2) < z.im := by
    intro z hz
    exact (abs_lt.mp (hK_strip z hz.1)).1
  have hconv_pos := theta_hat_converges_Xi_on_compact_upper Kpos hKpos_compact hKpos_upper hKpos_strip
  have hconv_neg := theta_hat_converges_Xi_on_compact_lower Kneg hKneg_compact hKneg_lower hKneg_strip
  have hK_eq : K = Kpos ∪ Kneg := by
    ext z
    constructor
    · intro hz
      by_cases hz0 : 0 ≤ z.im
      · exact Or.inl ⟨hz, hz0⟩
      · exact Or.inr ⟨hz, le_of_not_ge hz0⟩
    · intro hz
      rcases hz with hzp | hzn
      · exact hzp.1
      · exact hzn.1
  rw [hK_eq]
  rw [Metric.tendstoUniformlyOn_iff] at hconv_pos hconv_neg ⊢
  intro ε hε
  have hεp := hconv_pos ε hε
  have hεn := hconv_neg ε hε
  filter_upwards [hεp, hεn] with lam hlam_p hlam_n
  intro z hz
  rcases hz with hzp | hzn
  · exact hlam_p z hzp
  · exact hlam_n z hzn

/-- **Théorème (RH sur la bande — 0 `sorry`).** Tous les zéros de `Ξ` **dans la bande** `|ℑz| < 1/2`
sont réels : Hurwitz (version bande `hurwitz_real_zeros_of_uniform_on_strip`) + la convergence
dérivée `theta_hat_converges_Xi_proved` + les zéros réels de chaque `θ̂_λ` (`theta_hat_real_zeros`).
C'est le remplacement (sur la bande) de l'ancien `e3_riemann_hypothesis` qui reposait sur
l'axiome `theta_hat_converges_Xi`. -/
theorem e3_riemann_hypothesis_on_strip : ∀ z : ℂ, |z.im| < 1 / 2 → Xi_complex z = 0 → z.im = 0 := by
  exact Hurwitz.hurwitz_real_zeros_of_uniform_on_strip (α := ℝ) (l := Filter.atTop)
    Xi_complex (fun lam : ℝ => theta_hat lam)
    Xi_complex_differentiable
    (fun lam => theta_hat_differentiable lam)
    theta_hat_converges_Xi_proved
    theta_hat_real_zeros
    Xi_complex_ne_zero

end ThetaHatCompact
