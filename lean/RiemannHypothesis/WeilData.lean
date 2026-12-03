/-
# WeilData.lean — Contrat « données de Weil » (Étape 4, tranche additive)

Regroupe les objets spectraux profonds et leurs normalisations en une structure
λ-paramétrique, pour rendre EXPLICITE le caractère conditionnel du théorème final :
« pour TOUTE `WeilData lam` satisfaisant les axiomes classiques, RH ».

Tranche ADDITIVE : définit le contrat et prouve que les objets globaux existants le
réalisent (`weilData`). Le recâblage des théorèmes (prendre `WeilData lam` en
paramètre partout) est un refactor ultérieur.
-/
import RiemannHypothesis.E2bErrorControl
import RiemannHypothesis.ZetaFunction

open Real
open scoped RealInnerProductSpace
open Filter

/-- Contrat : objets spectraux + normalisations, pour un `λ` fixé. -/
structure WeilData (lam : ℝ) where
  theta_x : L2even        -- minimiseur recentré θ_x (§3.3, éq. (3))
  ansatz  : L2even        -- ansatz prolate k_λ (§7.1, éq. (9))
  kernel  : L2even        -- état fondamental exact k = E(h) (Thm 6.2, éq. (6))
  groundEnergy : ℝ        -- ε₀(λ) = min spec A_λ|H₊ (§8.2)
  gap          : ℝ        -- δ(λ) = ε₁ − ε₀ (§8.2)
  band         : ℝ        -- L_λ = 2 log λ, support du noyau de Weil (§3.1)
  theta_norm  : ‖theta_x‖ = 1
  ansatz_norm : ‖ansatz‖ = 1
  thetaHat : ℂ → ℂ   -- transformée de Mellin du minimiseur recentré θ̂_x
  e3_triangle : ∀ (hlam : 1 < lam) (z : ℂ),
    ‖thetaHat z - Complex.ofReal (Xi_function z.re)‖ ≤
      Real.sqrt band * Real.exp (π * |z.im| * band) * ‖theta_x - (⟪theta_x, ansatz⟫ : ℝ) • ansatz‖ +
      ‖(⟪theta_x, ansatz⟫ : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖
  e3_error : ∀ (_hlam : 1 < lam) (_α : ℝ),
    ‖theta_x - (⟪theta_x, ansatz⟫ : ℝ) • ansatz‖ ≤ Real.sqrt (excess lam / gap)

-- La réalisation `weilData` (le `def : WeilData lam` depuis les objets globaux) a été
-- déplacée dans `E3Convergence.lean` : elle dépend de `thetaAnsatz`/`theta_hat`/
-- `e3_triangle_bound`/`e3_error_bound`, définis là-bas.

/-- **Motif paramétrique (démonstration).** Pour TOUTE `WeilData lam`, le coefficient de
projection `|⟨theta_x, ansatz⟩| ≤ 1` — c'est Cauchy–Schwarz + les champs de normalisation
(`theta_norm`, `ansatz_norm`). C'est exactement la forme que prendront les théorèmes une fois
le recâblage d'Étape 4 effectué (chaque énoncé prendra `(W : WeilData lam)` au lieu des
objets globaux). -/
theorem weilData_projectionCoeff_abs_le_one (W : WeilData lam) :
    |⟪W.theta_x, W.ansatz⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm W.theta_x W.ansatz
  rw [W.theta_norm, W.ansatz_norm] at h
  simpa using h

/-- **`e3_assembly` paramétrique (tranche 1 du recâblage).** Pour TOUTE `WeilData lam`, la borne
d'assemblage E3 se déduit des champs `e3_triangle` (λ-dépendant) + `e3_error` : la forme **correcte**
(sans `C` universel, avec le facteur de Mellin `√(band)·e^{π·band·|ℑz|}` et le terme exact
`‖c·k̂_λ − Ξ‖`). -/
theorem weilData_e3_assembly (W : WeilData lam) (α : ℝ) (hlam : 1 < lam) (hα : |α| < 1 / 2) (z : ℂ) (hz : z.im = α) :
    ‖W.thetaHat z - Complex.ofReal (Xi_function z.re)‖ ≤
      Real.sqrt W.band * Real.exp (π * |α| * W.band) * Real.sqrt (excess lam / W.gap) +
      ‖(⟪W.theta_x, W.ansatz⟫ : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by
  have htri := W.e3_triangle hlam z
  have herr := W.e3_error hlam α
  have hzabs : |z.im| = |α| := by rw [hz]
  have hfac_nonneg : 0 ≤ Real.sqrt W.band * Real.exp (π * |α| * W.band) := by
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have hA : Real.sqrt W.band * Real.exp (π * |z.im| * W.band) * ‖W.theta_x - (⟪W.theta_x, W.ansatz⟫ : ℝ) • W.ansatz‖ ≤
      Real.sqrt W.band * Real.exp (π * |α| * W.band) * Real.sqrt (excess lam / W.gap) := by
    rw [hzabs]
    exact mul_le_mul_of_nonneg_left herr hfac_nonneg
  exact le_trans htri (add_le_add hA (le_refl _))

/-- **`e3_assembly_uniform` paramétrique (tranche ThetaHat).** Pour toute FAMILLE `(W lam)` de
`WeilData` et la borne triangulaire uniforme `htri_unif`, la borne d'assemblage uniforme sur
l'axe réel (`z.im = 0`, `∀ᶠ λ`) s'en déduit (Fact 6.4 uniforme + `|c| ≤ 1`). -/
theorem weilData_e3_assembly_uniform
    (W : ∀ lam : ℝ, WeilData lam)
    (htri_unif : ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, ∀ hlam : 1 < lam, ∀ z : ℂ,
      ‖(W lam).thetaHat z - Complex.ofReal (Xi_function z.re)‖ ≤
        C * ‖(W lam).theta_x - (⟪(W lam).theta_x, (W lam).ansatz⟫ : ℝ) • (W lam).ansatz‖ +
        |⟪(W lam).theta_x, (W lam).ansatz⟫| * ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ lam in atTop, ∀ z : ℂ, z.im = 0 →
      ‖(W lam).thetaHat z - Complex.ofReal (Xi_function z.re)‖ ≤
        C * (Real.sqrt (excess lam / (W lam).gap) + fact64_rate lam 0) := by
  rcases htri_unif with ⟨C₁, hC₁, htri⟩
  rcases fact64UniformConstant_spec 0 (by norm_num : |(0:ℝ)| < 1/2) with ⟨hc, hfact⟩
  let C : ℝ := C₁ + fact64UniformConstant 0
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1] with lam hlam
  intro z hz
  have herr := (W lam).e3_error hlam 0
  have htri_z := htri lam hlam z
  have hcoeff : |⟪(W lam).theta_x, (W lam).ansatz⟫| ≤ 1 := weilData_projectionCoeff_abs_le_one (W lam)
  have h1 : C₁ * ‖(W lam).theta_x - (⟪(W lam).theta_x, (W lam).ansatz⟫ : ℝ) • (W lam).ansatz‖ ≤
      C₁ * Real.sqrt (excess lam / (W lam).gap) :=
    mul_le_mul_of_nonneg_left herr (le_of_lt hC₁)
  have h2 : |⟪(W lam).theta_x, (W lam).ansatz⟫| * ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤
      |⟪(W lam).theta_x, (W lam).ansatz⟫| * (fact64UniformConstant 0 * fact64_rate lam 0) :=
    mul_le_mul_of_nonneg_left (hfact lam hlam z hz) (abs_nonneg ⟪(W lam).theta_x, (W lam).ansatz⟫)
  have hmain : ‖(W lam).thetaHat z - Complex.ofReal (Xi_function z.re)‖ ≤
      C₁ * Real.sqrt (excess lam / (W lam).gap) +
        |⟪(W lam).theta_x, (W lam).ansatz⟫| * (fact64UniformConstant 0 * fact64_rate lam 0) :=
    le_trans htri_z (add_le_add h1 h2)
  have hcoeff_c : |⟪(W lam).theta_x, (W lam).ansatz⟫| * fact64UniformConstant 0 ≤ 1 * fact64UniformConstant 0 :=
    mul_le_mul_of_nonneg_right hcoeff (le_of_lt hc)
  have hfinal : C₁ * Real.sqrt (excess lam / (W lam).gap) +
        |⟪(W lam).theta_x, (W lam).ansatz⟫| * (fact64UniformConstant 0 * fact64_rate lam 0) ≤
      C * (Real.sqrt (excess lam / (W lam).gap) + fact64_rate lam 0) := by
    have hsqrt : 0 ≤ Real.sqrt (excess lam / (W lam).gap) := Real.sqrt_nonneg _
    have hrate : 0 ≤ fact64_rate lam 0 := by
      unfold fact64_rate
      have hlam0 : 0 < lam := by linarith
      have hrpow : 0 ≤ lam ^ (-1/2 - (0:ℝ)) := Real.rpow_nonneg (le_of_lt hlam0) _
      have hpos : 0 < (1:ℝ) - 2 * (0:ℝ) := by norm_num
      exact mul_nonneg hrpow (inv_nonneg.mpr (le_of_lt hpos))
    have hC₁_le : C₁ ≤ C := by dsimp [C]; nlinarith [le_of_lt hc]
    have hcc_le : |⟪(W lam).theta_x, (W lam).ansatz⟫| * fact64UniformConstant 0 ≤ C := by
      dsimp [C]
      exact le_trans (by simpa using hcoeff_c) (le_add_of_nonneg_left (le_of_lt hC₁))
    have hterm1 : C₁ * Real.sqrt (excess lam / (W lam).gap) ≤ C * Real.sqrt (excess lam / (W lam).gap) :=
      mul_le_mul_of_nonneg_right hC₁_le hsqrt
    have hterm2 : |⟪(W lam).theta_x, (W lam).ansatz⟫| * (fact64UniformConstant 0 * fact64_rate lam 0) ≤
        C * fact64_rate lam 0 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcc_le hrate
    nlinarith [hterm1, hterm2]
  exact le_trans hmain hfinal

