/-
# ThetaHatConvergence.lean — Stage 4 (axe réel) : `θ̂_λ → Ξ` uniformément sur ℝ

Assemblage du Stage 4 du plan `theta_hat_converges_Xi`, **d'abord sur l'axe réel**
(`{z | z.im = 0}`), le cas le plus honnête :

- la **borne uniforme** `‖θ̂_λ(z) − Ξ(z.re)‖ ≤ C·(√(excess_bound) + fact64_rate)` (hypothèse) ;
- la **décroissance de l'excès** `√(excess_bound λ 0) → 0` (hypothèse — le « verrou 2 ») ;
- la **décroissance du taux** `fact64_rate → 0` (PROUVÉE : `fact64_rate_tendsto_zero`) ;
- le **pont** `Xi_complex = Xi_function` sur ℝ (`Xi_complex_agrees`, PROUVÉ dans
  `Fact65XiAgree`) ;
- le **maillon** `UniformConvergenceBridge.tendstoUniformlyOn_of_eventual_dist_le` (prouvé).

Résultat : `TendstoUniformlyOn (fun lam => theta_hat lam) Xi_complex atTop {z | z.im = 0}`,
en **théorème 0 `sorry`**, conditionnel aux deux hypothèses `hbounds` et `hexcess` (le contenu
analytique non encore formalisé), et à l'identité `Xi_complex_agrees` (désormais un théorème,
prouvé dans `Fact65XiAgree.lean`).
-/
import RiemannHypothesis.E3Convergence
import RiemannHypothesis.Parity
import RiemannHypothesis.Fact65XiAgree
import RiemannHypothesis.UniformConvergenceBridge

open Filter Set
open scoped Topology
open scoped RealInnerProductSpace

namespace ThetaHatConvergence

/-- **Théorème (Stage 4 — axe réel, assemblé, 0 `sorry`).** Si la borne d'assemblage
`‖θ̂_λ(z) − Ξ(z.re)‖ ≤ δ λ` (éventuellement en `λ`, sur tout `z` avec `z.im = 0`) et si `δ λ → 0`,
alors `θ̂_λ → Xi_complex` **uniformément sur l'axe réel** `{z | z.im = 0}`.

Le pont `ofReal (Xi_function z.re) = Xi_complex z` sur l'axe réel vient de `Xi_complex_agrees`
(théorème de `Fact65XiAgree`). -/
theorem theta_hat_converges_Xi_on_real
    (δ : ℝ → ℝ)
    (hδ : Tendsto δ atTop (nhds 0))
    (hbounds : ∀ᶠ lam in atTop, ∀ z : ℂ, z.im = 0 →
      ‖theta_hat lam z - Complex.ofReal (Xi_function z.re)‖ ≤ δ lam) :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop {z : ℂ | z.im = 0} := by
  -- la borne uniforme, transférée contre `Xi_complex`.
  have hb : ∀ᶠ lam in atTop, ∀ z ∈ ({z : ℂ | z.im = 0}), dist (theta_hat lam z) (Xi_complex z) ≤ δ lam := by
    filter_upwards [hbounds] with lam hlam
    intro z hz
    have hz0 : z.im = 0 := hz
    have hb_z := hlam z hz0
    have h_eq : Complex.ofReal (Xi_function z.re) = Xi_complex z := by
      have hzr : z = (z.re : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa using hz0
      calc
        Complex.ofReal (Xi_function z.re) = Xi_complex (z.re : ℂ) := by
          simpa using (Xi_complex_agrees z.re).symm
        _ = Xi_complex z := congrArg Xi_complex hzr.symm
    rw [← h_eq]
    simpa [dist_eq_norm] using hb_z
  exact UniformConvergenceBridge.tendstoUniformlyOn_of_eventual_dist_le hδ hb

/-- **Corollaire (compacts ⊂ ℝ).** La convergence uniforme sur l'axe réel se restreint à tout
sous-ensemble `K ⊆ {z | z.im = 0}` (en particulier tout compact de l'axe réel). -/
theorem theta_hat_converges_Xi_on_real_subset
    (δ : ℝ → ℝ)
    (hδ : Tendsto δ atTop (nhds 0))
    (hbounds : ∀ᶠ lam in atTop, ∀ z : ℂ, z.im = 0 →
      ‖theta_hat lam z - Complex.ofReal (Xi_function z.re)‖ ≤ δ lam)
    (K : Set ℂ) (hK : K ⊆ {z : ℂ | z.im = 0}) :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop K :=
  (theta_hat_converges_Xi_on_real δ hδ hbounds).mono hK

/-- **Théorème (Paley–Wiener pour `θ̂_λ − Ξ`, PROUVÉ — 0 `sorry`).** `θ̂_λ` est de type exponentiel
(`theta_hat_exp_type`, Paley–Wiener pour une TF à support compact via `weil_toeplitz_hypotheses`) et
`Ξ = Xi_complex` est de type exponentiel (`Xi_complex_exp_type`, classique) ; leur différence l'est
donc aussi par inégalité triangulaire. Remplace l'ancien `axiom theta_hat_paley_wiener_type`. -/
theorem theta_hat_paley_wiener_type (lam : ℝ) :
    ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧
      ∀ z : ℂ, ‖theta_hat lam z - Xi_complex z‖ ≤ M * Real.exp (τ * |z.im|) := by
  rcases theta_hat_exp_type lam with ⟨M₁, τ₁, hM₁, hτ₁, hθ⟩
  rcases Xi_complex_exp_type with ⟨M₂, τ₂, hM₂, hτ₂, hΞ⟩
  let M : ℝ := M₁ + M₂
  let τ : ℝ := max τ₁ τ₂
  refine ⟨M, τ, ?_, ?_, ?_⟩
  · dsimp [M]; exact add_pos hM₁ hM₂
  · dsimp [τ]; exact lt_of_lt_of_le hτ₁ (le_max_left τ₁ τ₂)
  · intro z
    have htri := norm_sub_le (theta_hat lam z) (Xi_complex z)
    have hθz := hθ z
    have hΞz := hΞ z
    have hsum : ‖theta_hat lam z‖ + ‖Xi_complex z‖ ≤
        M₁ * Real.exp (τ₁ * |z.im|) + M₂ * Real.exp (τ₂ * |z.im|) := add_le_add hθz hΞz
    have hmax1 : Real.exp (τ₁ * |z.im|) ≤ Real.exp (τ * |z.im|) := by
      apply Real.exp_le_exp.mpr
      have hτ1max : τ₁ ≤ τ := by dsimp [τ]; exact le_max_left τ₁ τ₂
      exact mul_le_mul_of_nonneg_right hτ1max (abs_nonneg z.im)
    have hmax2 : Real.exp (τ₂ * |z.im|) ≤ Real.exp (τ * |z.im|) := by
      apply Real.exp_le_exp.mpr
      have hτ2max : τ₂ ≤ τ := by dsimp [τ]; exact le_max_right τ₁ τ₂
      exact mul_le_mul_of_nonneg_right hτ2max (abs_nonneg z.im)
    have hterm1 : M₁ * Real.exp (τ₁ * |z.im|) ≤ M₁ * Real.exp (τ * |z.im|) :=
      mul_le_mul_of_nonneg_left hmax1 (le_of_lt hM₁)
    have hterm2 : M₂ * Real.exp (τ₂ * |z.im|) ≤ M₂ * Real.exp (τ * |z.im|) :=
      mul_le_mul_of_nonneg_left hmax2 (le_of_lt hM₂)
    have hsum2 : M₁ * Real.exp (τ₁ * |z.im|) + M₂ * Real.exp (τ₂ * |z.im|) ≤
        M₁ * Real.exp (τ * |z.im|) + M₂ * Real.exp (τ * |z.im|) := add_le_add hterm1 hterm2
    have hfinal : M₁ * Real.exp (τ * |z.im|) + M₂ * Real.exp (τ * |z.im|) =
        M * Real.exp (τ * |z.im|) := by dsimp [M]; ring
    calc
      ‖theta_hat lam z - Xi_complex z‖ ≤ ‖theta_hat lam z‖ + ‖Xi_complex z‖ := htri
      _ ≤ M₁ * Real.exp (τ₁ * |z.im|) + M₂ * Real.exp (τ₂ * |z.im|) := hsum
      _ ≤ M₁ * Real.exp (τ * |z.im|) + M₂ * Real.exp (τ * |z.im|) := hsum2
      _ = M * Real.exp (τ * |z.im|) := hfinal

/-- **Théorème (extension à la bande, ligne par ligne — 0 `sorry`).** Si la borne sur l'axe réel
`‖θ̂_λ(x) − Ξ(x)‖ ≤ δ λ` (avec `δ λ → 0`) et le type exponentiel uniforme `(M, τ)`
(`‖θ̂_λ(z) − Ξ(z)‖ ≤ M·e^{τ·|ℑz|}`) sont donnés, alors par le théorème des trois lignes de
Hadamard (`fact64_three_lines_exp`), `θ̂_λ → Ξ` **uniformément sur chaque ligne** `{z | z.im = t·α}`
(`0 ≤ t < 1`, `0 < α`) : la borne y est `δ λ^{1−t}·(M·e^{τ·α})^t → 0`.

C'est l'extension du Stage 4 de l'axe réel (`t = 0`) à toute ligne de la bande (`0 < t < 1`).
Les hypothèses non-classiques sont la borne réelle `hbounds` (décroissante) et le type exponentiel
`h_exp` (la forme uniforme de l'axiome `theta_hat_paley_wiener_type`). -/
theorem theta_hat_converges_Xi_on_line
    (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (nhds 0))
    (hbounds : ∀ᶠ lam in atTop, ∀ x : ℝ, ‖theta_hat lam (x : ℂ) - Xi_complex (x : ℂ)‖ ≤ δ lam)
    (M τ : ℝ) (hM : 0 < M)
    (h_exp : ∀ᶠ lam in atTop, ∀ z : ℂ, ‖theta_hat lam z - Xi_complex z‖ ≤ M * Real.exp (τ * |z.im|))
    (α t : ℝ) (hα : 0 < α) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop {z : ℂ | z.im = t * α} := by
  let ε : ℝ → ℝ := fun lam => δ lam ^ (1 - t) * (M * Real.exp (τ * α)) ^ t
  -- (a) le taux interpolé `ε λ → 0` (car `δ λ → 0` et `1 − t > 0`).
  have hε : Tendsto ε atTop (nhds 0) := by
    have hp : 0 < 1 - t := by linarith
    have hpow : Tendsto (fun lam : ℝ => δ lam ^ (1 - t)) atTop (nhds 0) :=
      hδ.rpow_const_nhds_zero hp
    dsimp [ε]
    simpa using (hpow.mul_const ((M * Real.exp (τ * α)) ^ t))
  -- (b) la borne interpolée sur la ligne `z.im = t·α`, via Hadamard.
  have hb : ∀ᶠ lam in atTop, ∀ z ∈ ({z : ℂ | z.im = t * α}),
      dist (theta_hat lam z) (Xi_complex z) ≤ ε lam := by
    have hδ_nonneg : ∀ᶠ lam in atTop, 0 ≤ δ lam := by
      filter_upwards [hbounds] with lam hb
      exact le_trans (norm_nonneg (theta_hat lam (0 : ℂ) - Xi_complex (0 : ℂ))) (hb 0)
    filter_upwards [hbounds, h_exp, hδ_nonneg] with lam hb_l h_exp_l hδ_l
    intro z hz
    have hline : z.im = t * α := hz
    have hf_diff : Differentiable ℂ (fun z : ℂ => theta_hat lam z - Xi_complex z) :=
      (theta_hat_differentiable lam).sub Xi_complex_differentiable
    have h3l := fact64_three_lines_exp (fun z : ℂ => theta_hat lam z - Xi_complex z) (δ lam) M τ α t
      hf_diff hδ_l (le_of_lt hM) hα ht0 (le_of_lt ht1) hb_l h_exp_l
    have hb_z := h3l z hline
    dsimp [ε]
    simpa [dist_eq_norm] using hb_z
  exact UniformConvergenceBridge.tendstoUniformlyOn_of_eventual_dist_le hε hb

/-- **Théorème (Paley–Wiener UNIFORME pour `θ̂_λ − Ξ`, PROUVÉ — 0 `sorry`).** `θ̂_λ` est de type
exponentiel uniformément en `λ` (`theta_hat_exp_type_uniform`) et `Ξ = Xi_complex` est de type
exponentiel (`Xi_complex_exp_type`) ; leur différence l'est donc aussi par inégalité triangulaire.
Remplace l'ancien `axiom theta_hat_paley_wiener_uniform`. -/
theorem theta_hat_paley_wiener_uniform :
    ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧
      ∀ᶠ lam in atTop, ∀ z : ℂ, ‖theta_hat lam z - Xi_complex z‖ ≤ M * Real.exp (τ * |z.im|) := by
  rcases theta_hat_exp_type_uniform with ⟨M₁, τ₁, hM₁, hτ₁, hθ⟩
  rcases Xi_complex_exp_type with ⟨M₂, τ₂, hM₂, hτ₂, hΞ⟩
  let M : ℝ := M₁ + M₂
  let τ : ℝ := max τ₁ τ₂
  refine ⟨M, τ, ?_, ?_, ?_⟩
  · dsimp [M]; exact add_pos hM₁ hM₂
  · dsimp [τ]; exact lt_of_lt_of_le hτ₁ (le_max_left τ₁ τ₂)
  · filter_upwards [hθ] with lam hθ_lam
    intro z
    have htri := norm_sub_le (theta_hat lam z) (Xi_complex z)
    have hθz := hθ_lam z
    have hΞz := hΞ z
    have hsum : ‖theta_hat lam z‖ + ‖Xi_complex z‖ ≤
        M₁ * Real.exp (τ₁ * |z.im|) + M₂ * Real.exp (τ₂ * |z.im|) := add_le_add hθz hΞz
    have hmax1 : Real.exp (τ₁ * |z.im|) ≤ Real.exp (τ * |z.im|) := by
      apply Real.exp_le_exp.mpr
      have hτ1max : τ₁ ≤ τ := by dsimp [τ]; exact le_max_left τ₁ τ₂
      exact mul_le_mul_of_nonneg_right hτ1max (abs_nonneg z.im)
    have hmax2 : Real.exp (τ₂ * |z.im|) ≤ Real.exp (τ * |z.im|) := by
      apply Real.exp_le_exp.mpr
      have hτ2max : τ₂ ≤ τ := by dsimp [τ]; exact le_max_right τ₁ τ₂
      exact mul_le_mul_of_nonneg_right hτ2max (abs_nonneg z.im)
    have hterm1 : M₁ * Real.exp (τ₁ * |z.im|) ≤ M₁ * Real.exp (τ * |z.im|) :=
      mul_le_mul_of_nonneg_left hmax1 (le_of_lt hM₁)
    have hterm2 : M₂ * Real.exp (τ₂ * |z.im|) ≤ M₂ * Real.exp (τ * |z.im|) :=
      mul_le_mul_of_nonneg_left hmax2 (le_of_lt hM₂)
    have hsum2 : M₁ * Real.exp (τ₁ * |z.im|) + M₂ * Real.exp (τ₂ * |z.im|) ≤
        M₁ * Real.exp (τ * |z.im|) + M₂ * Real.exp (τ * |z.im|) := add_le_add hterm1 hterm2
    have hfinal : M₁ * Real.exp (τ * |z.im|) + M₂ * Real.exp (τ * |z.im|) =
        M * Real.exp (τ * |z.im|) := by dsimp [M]; ring
    calc
      ‖theta_hat lam z - Xi_complex z‖ ≤ ‖theta_hat lam z‖ + ‖Xi_complex z‖ := htri
      _ ≤ M₁ * Real.exp (τ₁ * |z.im|) + M₂ * Real.exp (τ₂ * |z.im|) := hsum
      _ ≤ M₁ * Real.exp (τ * |z.im|) + M₂ * Real.exp (τ * |z.im|) := hsum2
      _ = M * Real.exp (τ * |z.im|) := hfinal

/-- **Pont `excess_bound ↔ excess` (désormais `rfl`, plus un axiome).** L'excès `excess_bound λ α`
(utilisé par `e3_assembly`) est *par définition* l'excès concret `excess λ = QW_λ(k_λ) − ε₀`
normalisé par le gap spectral `δ = spectralGap λ` : `excess_bound λ α = excess λ / spectralGap λ`
(le « Δ/δ » de `e_2b`). C'était un axiome ; `excess_bound` étant maintenant une `def`
(`E3Convergence.excess_bound`), le pont est `rfl`. -/
theorem excess_bound_eq (lam α : ℝ) : excess_bound lam α = excess lam / spectralGap lam := rfl

/-- **Théorème (décroissance de `√(excess_bound)` — PROUVÉ via le pont, 0 `sorry`).** Si le gap
spectral est minoré par `1` (éventuellement) et si l'excès `excess λ → 0` (avec `0 ≤ excess λ`),
alors `√(excess_bound λ α) → 0` : c'est le « verrou 2 » levé — la décroissance de l'excès (prouvée
conditionnellement par `excess_tendsto_zero`) se transporte à l'excès normalisé `excess_bound`. -/
theorem excess_bound_sqrt_tendsto_zero
    (α : ℝ)
    (hgap : ∀ᶠ lam in atTop, 1 ≤ spectralGap lam)
    (hexc : Tendsto (fun lam : ℝ => excess lam) atTop (nhds 0))
    (hexc_nonneg : ∀ᶠ lam in atTop, 0 ≤ excess lam) :
    Tendsto (fun lam : ℝ => Real.sqrt (excess_bound lam α)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun lam : ℝ => Real.sqrt (excess lam)) atTop (nhds 0) := by
    simpa using (hexc.sqrt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) hsqrt ?_ ?_
  · filter_upwards with lam
    exact Real.sqrt_nonneg (excess_bound lam α)
  · filter_upwards [hgap, hexc_nonneg] with lam hgap_l hexc_l
    have hgap_pos : 0 < spectralGap lam := by linarith
    have hdiv : excess lam / spectralGap lam ≤ excess lam := by
      rw [div_le_iff₀ hgap_pos]
      simpa using (mul_le_mul_of_nonneg_left hgap_l hexc_l)
    have hsqrt_le : Real.sqrt (excess_bound lam α) ≤ Real.sqrt (excess lam) := by
      rw [excess_bound_eq lam α]
      exact Real.sqrt_le_sqrt hdiv
    exact hsqrt_le

/-- **Lemme (monotonie du taux interpolé).** Pour `0 ≤ δ ≤ C`, `0 ≤ t ≤ t₀ < 1` :
`δ^{1−t}·C^t ≤ δ^{1−t₀}·C^{t₀}` (le maximum du taux de Hadamard sur `[0, t₀]` est atteint en `t₀`). -/
lemma three_lines_bound_mono (δ C t t₀ : ℝ)
    (hδ0 : 0 ≤ δ) (hδC : δ ≤ C) (hC0 : 0 ≤ C)
    (htt0 : t ≤ t₀) (ht0pos : 0 < t₀) (ht01 : t₀ < 1) :
    δ ^ (1 - t) * C ^ t ≤ δ ^ (1 - t₀) * C ^ t₀ := by
  -- (a) `δ^{t₀−t} ≤ C^{t₀−t}` (base δ ≤ C, exposant t₀−t ≥ 0).
  have ht0t : 0 ≤ t₀ - t := by linarith
  have hδpow_le : δ ^ (t₀ - t) ≤ C ^ (t₀ - t) :=
    Real.rpow_le_rpow hδ0 hδC ht0t
  -- (b) `C^{t₀−t}·C^t = C^{t₀}` (rpow_add').
  have hC_add : C ^ (t₀ - t) * C ^ t = C ^ t₀ := by
    have h := Real.rpow_add' hC0 (by linarith : (t₀ - t) + t ≠ 0)
    simpa [show (t₀ - t) + t = t₀ by ring] using h.symm
  -- (c) `δ^{t₀−t}·C^t ≤ C^{t₀}`.
  have hδC_le : δ ^ (t₀ - t) * C ^ t ≤ C ^ t₀ := by
    calc
      δ ^ (t₀ - t) * C ^ t ≤ C ^ (t₀ - t) * C ^ t :=
        mul_le_mul_of_nonneg_right hδpow_le (Real.rpow_nonneg hC0 t)
      _ = C ^ t₀ := hC_add
  -- (d) `δ^{1−t} = δ^{1−t₀}·δ^{t₀−t}` (rpow_add'), puis multiplier (c) par `δ^{1−t₀} ≥ 0`.
  have hδ_decomp : δ ^ (1 - t) = δ ^ (1 - t₀) * δ ^ (t₀ - t) := by
    have h := Real.rpow_add' hδ0 (by linarith : (1 - t₀) + (t₀ - t) ≠ 0)
    simpa [show (1 - t₀) + (t₀ - t) = 1 - t by ring] using h
  calc
    δ ^ (1 - t) * C ^ t
        = δ ^ (1 - t₀) * δ ^ (t₀ - t) * C ^ t := by rw [hδ_decomp]
    _   = δ ^ (1 - t₀) * (δ ^ (t₀ - t) * C ^ t) := by ring
    _   ≤ δ ^ (1 - t₀) * C ^ t₀ :=
          mul_le_mul_of_nonneg_left hδC_le (Real.rpow_nonneg hδ0 (1 - t₀))

/- La parité de `θ̂_λ` (`theta_hat lam (-z) = theta_hat lam z`) et de `Ξ`
(`Xi_complex (-z) = Xi_complex z`) est **prouvée** dans `Parity.lean` :
`Parity.theta_hat_even` (noyau de Weil pair `weilKernel_even` + changement de variable
`x ↦ −x`) et `Parity.Xi_complex_even` (équation fonctionnelle `completedRiemannZeta₀_one_sub`). -/

/-- **Théorème (recollement sur la bande supérieure — 0 `sorry`).** La convergence sur l'axe réel
(`hbounds`, `δ λ → 0`) + le type exponentiel uniforme (`h_exp`, Hadamard trois-lignes) donnent
`θ̂_λ → Ξ` **uniformément sur la sous-bande fermée** `{z | 0 ≤ z.im ≤ β}` pour `0 < β < α`.

Pour `z` dans la sous-bande, `t = z.im/α ≤ β/α =: t₀ < 1`, et la borne de Hadamard
`δ^{1−t}·C^t` est majorée (par monotonie, `three_lines_bound_mono`) par `δ^{1−t₀}·C^{t₀} → 0`.
C'est le recollement du Stage 4 : tout compact de la bande `|ℑz| < 1/2` est contenu dans une telle
sous-bande. -/
theorem theta_hat_converges_Xi_on_strip
    (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (nhds 0))
    (hbounds : ∀ᶠ lam in atTop, ∀ x : ℝ, ‖theta_hat lam (x : ℂ) - Xi_complex (x : ℂ)‖ ≤ δ lam)
    (M τ : ℝ) (hM : 0 < M)
    (h_exp : ∀ᶠ lam in atTop, ∀ z : ℂ, ‖theta_hat lam z - Xi_complex z‖ ≤ M * Real.exp (τ * |z.im|))
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hβα : β < α) :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop
      {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} := by
  let t₀ : ℝ := β / α
  let C : ℝ := M * Real.exp (τ * α)
  have ht0pos : 0 < t₀ := div_pos hβ hα
  have ht0lt1 : t₀ < 1 := (div_lt_one hα).mpr hβα
  have hCpos : 0 < C := mul_pos hM (Real.exp_pos (τ * α))
  let ε : ℝ → ℝ := fun lam => δ lam ^ (1 - t₀) * C ^ t₀
  -- (a) le taux `ε λ → 0`.
  have hε : Tendsto ε atTop (nhds 0) := by
    have hp : 0 < 1 - t₀ := by linarith
    have hpow : Tendsto (fun lam : ℝ => δ lam ^ (1 - t₀)) atTop (nhds 0) :=
      hδ.rpow_const_nhds_zero hp
    dsimp [ε]
    simpa using (hpow.mul_const (C ^ t₀))
  -- (b) la borne uniforme sur la sous-bande.
  have hb : ∀ᶠ lam in atTop, ∀ z ∈ ({z : ℂ | 0 ≤ z.im ∧ z.im ≤ β}),
      dist (theta_hat lam z) (Xi_complex z) ≤ ε lam := by
    have hδ_nonneg : ∀ᶠ lam in atTop, 0 ≤ δ lam := by
      filter_upwards [hbounds] with lam hb
      exact le_trans (norm_nonneg (theta_hat lam (0 : ℂ) - Xi_complex (0 : ℂ))) (hb 0)
    have hδ_le_C : ∀ᶠ lam in atTop, δ lam ≤ C := by
      filter_upwards [hδ.eventually (Iio_mem_nhds hCpos)] with lam hlam
      exact le_of_lt hlam
    filter_upwards [hbounds, h_exp, hδ_nonneg, hδ_le_C] with lam hb_l h_exp_l hδ_l hδC_l
    intro z hz
    rcases hz with ⟨hz0, hzβ⟩
    let t : ℝ := z.im / α
    have ht_nonneg : 0 ≤ t := by dsimp [t]; exact div_nonneg hz0 (le_of_lt hα)
    have ht_le : t ≤ t₀ := by
      dsimp [t, t₀]
      exact div_le_div_of_nonneg_right hzβ (le_of_lt hα)
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht_le ht0lt1
    have hzline : z.im = t * α := by
      dsimp [t]
      exact (div_mul_cancel₀ z.im (ne_of_gt hα)).symm
    have hf_diff : Differentiable ℂ (fun z : ℂ => theta_hat lam z - Xi_complex z) :=
      (theta_hat_differentiable lam).sub Xi_complex_differentiable
    have h3l := fact64_three_lines_exp (fun z : ℂ => theta_hat lam z - Xi_complex z) (δ lam) M τ α t
      hf_diff hδ_l (le_of_lt hM) hα ht_nonneg (le_of_lt ht_lt1) hb_l h_exp_l
    have hb_z := h3l z hzline
    have hb_zC : ‖theta_hat lam z - Xi_complex z‖ ≤ δ lam ^ (1 - t) * C ^ t := by
      simpa [C] using hb_z
    have hmono := three_lines_bound_mono (δ lam) C t t₀ hδ_l hδC_l hCpos.le ht_le ht0pos ht0lt1
    have hle : ‖theta_hat lam z - Xi_complex z‖ ≤ ε lam := by
      dsimp [ε]
      exact le_trans hb_zC hmono
    simpa [dist_eq_norm] using hle
  exact UniformConvergenceBridge.tendstoUniformlyOn_of_eventual_dist_le hε hb

/-- **Théorème (recollement sur la bande complète `|ℑz| ≤ β` — 0 `sorry`).** Même hypothèses que
`theta_hat_converges_Xi_on_strip`, mais sur la **bande complète** `{z | |z.im| ≤ β}` (supérieure ET
inférieure), par parité (`theta_hat_even` + `Xi_complex_even`) : le demi-plan inférieur se ramène au
supérieur par `z ↦ −z`. -/
theorem theta_hat_converges_Xi_on_full_band
    (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (nhds 0))
    (hbounds : ∀ᶠ lam in atTop, ∀ x : ℝ, ‖theta_hat lam (x : ℂ) - Xi_complex (x : ℂ)‖ ≤ δ lam)
    (M τ : ℝ) (hM : 0 < M)
    (h_exp : ∀ᶠ lam in atTop, ∀ z : ℂ, ‖theta_hat lam z - Xi_complex z‖ ≤ M * Real.exp (τ * |z.im|))
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hβα : β < α) :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop {z : ℂ | |z.im| ≤ β} := by
  let t₀ : ℝ := β / α
  let C : ℝ := M * Real.exp (τ * α)
  have ht0pos : 0 < t₀ := div_pos hβ hα
  have ht0lt1 : t₀ < 1 := (div_lt_one hα).mpr hβα
  have hCpos : 0 < C := mul_pos hM (Real.exp_pos (τ * α))
  let ε : ℝ → ℝ := fun lam => δ lam ^ (1 - t₀) * C ^ t₀
  have hε : Tendsto ε atTop (nhds 0) := by
    have hp : 0 < 1 - t₀ := by linarith
    have hpow : Tendsto (fun lam : ℝ => δ lam ^ (1 - t₀)) atTop (nhds 0) :=
      hδ.rpow_const_nhds_zero hp
    dsimp [ε]
    simpa using (hpow.mul_const (C ^ t₀))
  have hb : ∀ᶠ lam in atTop, ∀ z ∈ ({z : ℂ | |z.im| ≤ β}),
      dist (theta_hat lam z) (Xi_complex z) ≤ ε lam := by
    have hδ_nonneg : ∀ᶠ lam in atTop, 0 ≤ δ lam := by
      filter_upwards [hbounds] with lam hb
      exact le_trans (norm_nonneg (theta_hat lam (0 : ℂ) - Xi_complex (0 : ℂ))) (hb 0)
    have hδ_le_C : ∀ᶠ lam in atTop, δ lam ≤ C := by
      filter_upwards [hδ.eventually (Iio_mem_nhds hCpos)] with lam hlam
      exact le_of_lt hlam
    filter_upwards [hbounds, h_exp, hδ_nonneg, hδ_le_C] with lam hb_l h_exp_l hδ_l hδC_l
    have h_upper : ∀ w : ℂ, 0 ≤ w.im → w.im ≤ β →
        ‖theta_hat lam w - Xi_complex w‖ ≤ δ lam ^ (1 - t₀) * C ^ t₀ := by
      intro w hw0 hwβ
      let t : ℝ := w.im / α
      have ht_nonneg : 0 ≤ t := by dsimp [t]; exact div_nonneg hw0 (le_of_lt hα)
      have ht_le : t ≤ t₀ := by
        dsimp [t, t₀]
        exact div_le_div_of_nonneg_right hwβ (le_of_lt hα)
      have ht_lt1 : t < 1 := lt_of_le_of_lt ht_le ht0lt1
      have hzline : w.im = t * α := by
        dsimp [t]
        exact (div_mul_cancel₀ w.im (ne_of_gt hα)).symm
      have hf_diff : Differentiable ℂ (fun z : ℂ => theta_hat lam z - Xi_complex z) :=
        (theta_hat_differentiable lam).sub Xi_complex_differentiable
      have h3l := fact64_three_lines_exp (fun z : ℂ => theta_hat lam z - Xi_complex z) (δ lam) M τ α t
        hf_diff hδ_l (le_of_lt hM) hα ht_nonneg (le_of_lt ht_lt1) hb_l h_exp_l
      have hb_z := h3l w hzline
      have hb_zC : ‖theta_hat lam w - Xi_complex w‖ ≤ δ lam ^ (1 - t) * C ^ t := by
        simpa [C] using hb_z
      have hmono := three_lines_bound_mono (δ lam) C t t₀ hδ_l hδC_l hCpos.le ht_le ht0pos ht0lt1
      exact le_trans hb_zC hmono
    intro z hz
    by_cases hzsign : 0 ≤ z.im
    · have hzβ : z.im ≤ β := by
        simpa [abs_of_nonneg hzsign] using hz
      have hb_z := h_upper z hzsign hzβ
      dsimp [ε]
      simpa [dist_eq_norm] using hb_z
    · have hzneg : z.im < 0 := lt_of_not_ge hzsign
      have h_neg0 : 0 ≤ (-z).im := by simpa using hzneg.le
      have h_negβ : (-z).im ≤ β := by
        have hzabs_eq : |z.im| = -z.im := abs_of_neg hzneg
        have hle : -z.im ≤ β := by simpa [hzabs_eq] using hz
        simpa using hle
      have hb_neg := h_upper (-z) h_neg0 h_negβ
      have hb_z : ‖theta_hat lam z - Xi_complex z‖ ≤ δ lam ^ (1 - t₀) * C ^ t₀ := by
        rw [← Parity.theta_hat_even lam z, ← Parity.Xi_complex_even z]
        exact hb_neg
      dsimp [ε]
      simpa [dist_eq_norm] using hb_z
  exact UniformConvergenceBridge.tendstoUniformlyOn_of_eventual_dist_le hε hb

/-- **Identité (PROUVÉE).** `error_norm² = ‖θ_x − c·k_λ‖² = 1 − c²` : la décomposition
orthogonale (`RayleighRitz.norm_sq_decomp`) avec `θ_x = c·k_λ + (θ_x − c·k_λ)` et
`⟪θ_x − c·k_λ, k_λ⟫ = 0` (définition de `c = projectionCoeff`). -/
lemma error_norm_sq_eq (lam : ℝ) :
    (error_norm lam) ^ 2 = 1 - (projectionCoeff lam) ^ 2 := by
  let c : ℝ := projectionCoeff lam
  let w : L2even := thetaAnsatz lam - c • weilAnsatz lam
  have hw_orth : ⟪w, weilAnsatz lam⟫ = 0 := by
    dsimp [w, c]
    have hn : ‖(weilAnsatz lam).1‖ ^ 2 = 1 := by
      have h1 : ‖(weilAnsatz lam).1‖ = 1 := by
        simpa using (weilAnsatz_norm lam)
      rw [h1]
      norm_num
    simp [inner_sub_left, inner_smul_left, projectionCoeff, hn]
  have hdecomp := RayleighRitz.norm_sq_decomp (φ := weilAnsatz lam) (w := w) (c := c)
    (weilAnsatz_norm lam) hw_orth
  have hsum : c • weilAnsatz lam + w = thetaAnsatz lam := by
    dsimp [w]
    abel
  have hw_norm : ‖w‖ = error_norm lam := by
    simpa [w, c, error_norm]
  have hmain : 1 = c ^ 2 + (error_norm lam) ^ 2 := by
    calc
      1 = ‖thetaAnsatz lam‖ ^ 2 := by rw [thetaAnsatz_norm lam]; norm_num
      _ = ‖c • weilAnsatz lam + w‖ ^ 2 := by rw [hsum]
      _ = c ^ 2 + ‖w‖ ^ 2 := hdecomp
      _ = c ^ 2 + (error_norm lam) ^ 2 := by rw [hw_norm]
  have hfinal : (error_norm lam) ^ 2 = 1 - c ^ 2 := by nlinarith [hmain]
  simpa [c] using hfinal

/-- **Lemme (PROUVÉ).** `1 − c ≤ Δ/δ` : positivité (`projectionCoeff_nonneg`) + Cauchy–Schwarz
(`projectionCoeff_abs_le_one`) donnent `1−c ≤ 1−c²` ; l'identité (`error_norm_sq_eq`) et la borne
d'`e_2b` (`e3_error_bound`, au carré) donnent `1−c² ≤ Δ/δ`. -/
lemma projectionCoeff_one_sub_le_excess_bound (lam : ℝ) (hlam : 1 < lam)
    (hgap_pos : 0 < spectralGap lam) :
    1 - projectionCoeff lam ≤ excess_bound lam 0 := by
  have hc_nonneg : 0 ≤ projectionCoeff lam := projectionCoeff_nonneg lam
  have hc_abs : |projectionCoeff lam| ≤ 1 := projectionCoeff_abs_le_one lam
  have hc_le_one : projectionCoeff lam ≤ 1 := le_trans (le_abs_self (projectionCoeff lam)) hc_abs
  have h1c : 1 - projectionCoeff lam ≤ 1 - (projectionCoeff lam) ^ 2 := by
    have hnonneg : 0 ≤ (projectionCoeff lam) * (1 - projectionCoeff lam) :=
      mul_nonneg hc_nonneg (sub_nonneg.mpr hc_le_one)
    nlinarith [hnonneg]
  have hsqerr : 1 - (projectionCoeff lam) ^ 2 = (error_norm lam) ^ 2 := by
    rw [error_norm_sq_eq lam]
  have h2c : 1 - (projectionCoeff lam) ^ 2 ≤ excess_bound lam 0 := by
    rw [hsqerr]
    have herr : error_norm lam ≤ Real.sqrt (excess_bound lam 0) := e3_error_bound lam 0 hlam
    have hb_nonneg : 0 ≤ excess_bound lam 0 := by
      rw [excess_bound]
      exact div_nonneg (excess_nonneg lam hlam) (le_of_lt hgap_pos)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (excess_bound lam 0) := Real.sqrt_nonneg _
    have herr_nonneg : 0 ≤ error_norm lam := norm_nonneg _
    have hsq := mul_le_mul herr herr herr_nonneg hsqrt_nonneg
    have hsqrt_sq : Real.sqrt (excess_bound lam 0) * Real.sqrt (excess_bound lam 0) = excess_bound lam 0 := by
      rw [← pow_two, Real.sq_sqrt hb_nonneg]
    calc
      (error_norm lam) ^ 2 = error_norm lam * error_norm lam := by ring
      _ ≤ Real.sqrt (excess_bound lam 0) * Real.sqrt (excess_bound lam 0) := hsq
      _ = excess_bound lam 0 := hsqrt_sq
  exact le_trans h1c h2c

/-- **Théorème (décroissance de `excess_bound` — PROUVÉ).** `excess_bound λ 0 → 0` : encadrement
`0 ≤ excess_bound λ 0 ≤ excess λ` (car `spectralGap λ ≥ 1` et `excess λ ≥ 0` éventuellement) et
`excess λ → 0`. -/
theorem excess_bound_tendsto_zero
    (hexc : Tendsto (fun lam : ℝ => excess lam) atTop (nhds 0))
    (hexc_nonneg : ∀ᶠ lam in atTop, 0 ≤ excess lam) :
    Tendsto (fun lam : ℝ => excess_bound lam 0) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) hexc ?_ ?_
  · filter_upwards [spectral_gap_lower_bound, hexc_nonneg] with lam hgap hex
    rw [excess_bound]
    exact div_nonneg hex (by linarith)
  · filter_upwards [spectral_gap_lower_bound, hexc_nonneg] with lam hgap hex
    have hgap_pos : 0 < spectralGap lam := by linarith
    have hdiv : excess lam / spectralGap lam ≤ excess lam := by
      rw [div_le_iff₀ hgap_pos]
      simpa using mul_le_mul_of_nonneg_left hgap hex
    simpa [excess_bound] using hdiv

/-- **Lemme (PROUVÉ).** Taux de décroissance de l'excès normalisé : `excess_bound λ 0 ≤ C₁·λ^{-1/4}`
éventuellement, avec `C₁ = 4·((30+|weilConstant|)·M+1)` (`excess_le_explicit_bound`, `α = 1/4`,
+ `spectralGap λ ≥ 1`). -/
lemma excess_bound_le_poly
    (M : ℝ) (hM : 0 ≤ M) (hfact : ∀ lam : ℝ, 1 < lam → (fact64Constant lam (1/4))^2 ≤ M) :
    ∀ᶠ lam in atTop,
      excess_bound lam 0 ≤ (((30 + |weilConstant|) * M + 1) * 4) * lam ^ (-(1/4 : ℝ)) := by
  let C₁ : ℝ := ((30 + |weilConstant|) * M + 1) * 4
  filter_upwards [Filter.eventually_gt_atTop 1, spectral_gap_lower_bound] with lam hlam hgap
  have hexp := excess_le_explicit_bound lam (1/4) hlam (by norm_num : |(1/4 : ℝ)| < 1/2)
  have hfc : (fact64Constant lam (1/4))^2 ≤ M := hfact lam hlam
  have hcoef : ((30 + |weilConstant|) * (fact64Constant lam (1/4))^2 + 1) ≤ (30 + |weilConstant|) * M + 1 := by
    have hle1 : (30 + |weilConstant|) * (fact64Constant lam (1/4))^2 ≤ (30 + |weilConstant|) * M :=
      mul_le_mul_of_nonneg_left hfc (by nlinarith [abs_nonneg weilConstant])
    nlinarith
  have hpow4 : lam ^ ((1:ℝ)/4 - 2 * (1/4)) = lam ^ (-(1/4 : ℝ)) := by
    congr 1; norm_num
  have hz4 : (1 - 2 * (1/4)) ^ (-2 : ℤ) = (4 : ℝ) := by norm_num
  have hle2 : excess lam ≤ C₁ * lam ^ (-(1/4 : ℝ)) := by
    have hlam0 : 0 < lam := by linarith
    have hpownonneg : 0 ≤ lam ^ ((1:ℝ)/4 - 2 * (1/4)) := Real.rpow_nonneg (le_of_lt hlam0) _
    have hzpow : 0 ≤ ((1 : ℝ) - 2 * ((1 : ℝ) / 4)) ^ (-2 : ℤ) := by
      have hsq : 0 ≤ ((1 : ℝ) - 2 * ((1 : ℝ) / 4)) ^ 2 := sq_nonneg _
      exact inv_nonneg.mpr hsq
    have hle3 : ((30 + |weilConstant|) * (fact64Constant lam (1/4))^2 + 1) *
        lam ^ ((1:ℝ)/4 - 2 * (1/4)) * (1 - 2 * (1/4)) ^ (-2 : ℤ) ≤
        ((30 + |weilConstant|) * M + 1) *
        lam ^ ((1:ℝ)/4 - 2 * (1/4)) * (1 - 2 * (1/4)) ^ (-2 : ℤ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hpownonneg) hzpow
    have hle4 : excess lam ≤ ((30 + |weilConstant|) * M + 1) *
        lam ^ ((1:ℝ)/4 - 2 * (1/4)) * (1 - 2 * (1/4)) ^ (-2 : ℤ) := le_trans hexp hle3
    rw [hpow4, hz4] at hle4
    dsimp [C₁]
    nlinarith [hle4]
  have hex_nonneg : 0 ≤ excess lam := excess_nonneg lam hlam
  have hgap_pos : 0 < spectralGap lam := by linarith
  have hdiv : excess_bound lam 0 ≤ excess lam := by
    rw [excess_bound]
    rw [div_le_iff₀ hgap_pos]
    simpa using mul_le_mul_of_nonneg_left hgap hex_nonneg
  exact le_trans hdiv hle2

/-- **Théorème (décroissance du terme croisé — PROUVÉ).** `√(weilBand λ)·√(excess_bound λ 0) → 0` :
la croissance polynomiale `√(weilBand λ) ≤ C·λ^{1/16}` (`weilBand_poly_growth`) est absorbée par la
décroissance `√(excess_bound λ 0) = O(λ^{−1/8})` (`excess_bound_le_poly`, `α = 1/4`). -/
theorem weilBand_sqrt_mul_excess_bound_sqrt_tendsto_zero
    (M : ℝ) (hM : 0 ≤ M) (hfact : ∀ lam : ℝ, 1 < lam → (fact64Constant lam (1/4))^2 ≤ M)
    (hexc_nonneg : ∀ lam : ℝ, 1 < lam → 0 ≤ excess lam) :
    Tendsto (fun lam : ℝ => Real.sqrt (weilBand lam) * Real.sqrt (excess_bound lam 0)) atTop (nhds 0) := by
  rcases weilBand_poly_growth with ⟨C, hC, hgrow⟩
  let C₁ : ℝ := ((30 + |weilConstant|) * M + 1) * 4
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    have hle : 0 ≤ (30 + |weilConstant|) * M + 1 := by nlinarith [hM, abs_nonneg weilConstant]
    positivity
  let D : ℝ := C * Real.sqrt C₁
  have hD : 0 ≤ D := mul_nonneg (le_of_lt hC) (Real.sqrt_nonneg C₁)
  have hrate : Tendsto (fun lam : ℝ => D * lam ^ (-(1/16 : ℝ))) atTop (nhds 0) := by
    have hpos : 0 < (1/16 : ℝ) := by norm_num
    have hpow : Tendsto (fun lam : ℝ => lam ^ (-(1/16 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hpos
    simpa [mul_comm] using hpow.const_mul D
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) hrate ?_ ?_
  · filter_upwards with lam
    exact mul_nonneg (Real.sqrt_nonneg (weilBand lam)) (Real.sqrt_nonneg (excess_bound lam 0))
  · filter_upwards [hgrow, excess_bound_le_poly M hM hfact, Filter.eventually_gt_atTop 1] with
        lam hg hexb hlam
    have hlam0 : 0 < lam := by linarith
    have hsqrt_bound : Real.sqrt (excess_bound lam 0) ≤ Real.sqrt C₁ * lam ^ (-(1/8 : ℝ)) := by
      have hsqrt_lam : Real.sqrt (lam ^ (-(1/4 : ℝ))) = lam ^ (-(1/8 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        rw [(Real.rpow_mul (le_of_lt hlam0) (-(1/4 : ℝ)) (1/2 : ℝ)).symm]
        congr 1; norm_num
      calc
        Real.sqrt (excess_bound lam 0) ≤ Real.sqrt (C₁ * lam ^ (-(1/4 : ℝ))) :=
          Real.sqrt_le_sqrt hexb
        _ = Real.sqrt C₁ * Real.sqrt (lam ^ (-(1/4 : ℝ))) :=
          Real.sqrt_mul hC₁ _
        _ = Real.sqrt C₁ * lam ^ (-(1/8 : ℝ)) := by rw [hsqrt_lam]
    have hb_nonneg : 0 ≤ Real.sqrt (excess_bound lam 0) := Real.sqrt_nonneg _
    have hg_nonneg : 0 ≤ C * lam ^ ((1 : ℝ) / 16) := by
      exact mul_nonneg (le_of_lt hC) (Real.rpow_nonneg (le_of_lt hlam0) _)
    have hd_nonneg : 0 ≤ Real.sqrt C₁ * lam ^ (-(1/8 : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg C₁) (Real.rpow_nonneg (le_of_lt hlam0) _)
    have hmul : Real.sqrt (weilBand lam) * Real.sqrt (excess_bound lam 0) ≤
        (C * lam ^ ((1 : ℝ) / 16)) * (Real.sqrt C₁ * lam ^ (-(1/8 : ℝ))) :=
      mul_le_mul hg hsqrt_bound hb_nonneg hg_nonneg
    have hpow : lam ^ ((1 : ℝ) / 16) * lam ^ (-(1/8 : ℝ)) = lam ^ (-(1/16 : ℝ)) := by
      rw [← Real.rpow_add hlam0]
      congr 1; norm_num
    have hfinal : (C * lam ^ ((1 : ℝ) / 16)) * (Real.sqrt C₁ * lam ^ (-(1/8 : ℝ))) =
        D * lam ^ (-(1/16 : ℝ)) := by
      dsimp [D]
      calc
        (C * lam ^ ((1 : ℝ) / 16)) * (Real.sqrt C₁ * lam ^ (-(1/8 : ℝ)))
            = C * (Real.sqrt C₁ * (lam ^ ((1 : ℝ) / 16) * lam ^ (-(1/8 : ℝ)))) := by ring
        _   = C * (Real.sqrt C₁ * lam ^ (-(1/16 : ℝ))) := by rw [hpow]
        _   = D * lam ^ (-(1/16 : ℝ)) := by ring
    rw [← hfinal]
    exact hmul

/- (⚠ L'`axiom spectral_gap_lower_bound` a été **supprimé** : il est désormais **prouvé** par
`E2bErrorControl.spectral_gap_lower_bound` — le gap fini `finiteGap λ → ∞` (asymptotique élémentaire)
transporté au gap spectral par le pont de Galerkin `galerkin_gap_bridge`.) -/

/-- **Théorème (uniformité de la constante de Fact 6.4 — PROUVÉ).** Pour `α = 1/4`, la constante
`fact64Constant λ (1/4)` est **uniformément bornée** : `∃ M ≥ 0, ∀ λ > 1, (fact64Constant λ (1/4))² ≤ M`.

⚠ Ce n'est **plus un axiome** : `fact64Constant` est désormais **défini** comme la constante
uniforme `fact64UniformConstant` de Fact 6.4 (`SlepianPollakLandau.lean`, extraite de l'axiome
uniforme `fact64_uniform_rate`). Comme cette constante ne dépend pas de `λ`, la borne est triviale
avec `M = (fact64Constant 0 (1/4))²`. -/
theorem fact64Constant_uniform :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ lam : ℝ, 1 < lam → (fact64Constant lam (1 / 4)) ^ 2 ≤ M := by
  refine ⟨(fact64Constant 0 (1 / 4)) ^ 2, sq_nonneg (fact64Constant 0 (1 / 4)), ?_⟩
  intro lam hlam
  exact le_refl ((fact64Constant 0 (1 / 4)) ^ 2)

/- (⚠ L'`axiom excess_nonneg` a été **supprimé** : il est désormais **prouvé** par
`E2bErrorControl.excess_nonneg` — le quotient de Rayleigh `⟪P_λ k_λ, k_λ⟫` est ≥ à l'infimum
`minPositiveEnergy` des quotients de Rayleigh sur la sphère unité (Rayleigh–Ritz), via la
positivité `weilOpP_nonneg`.) -/

/-- **Théorème (borne d'assemblage CORRECTE sur l'axe réel — 0 `sorry`).** Remplace l'ancien
`e3_assembly_uniform` (dont la borne `C·error_norm` à constante universelle était **fausse**,
cf. la NOTE d'`E3Convergence`) par la forme λ-dépendante correcte : en composant
`e3_triangle_bound_corrected` (PROUVÉ) + `e3_error_bound` (e_2b) + Fact 6.4 uniforme
(`fact64UniformConstant_spec`) + `Xi_complex_exp_type`, on obtient, pour `λ` assez grand et tout
`z` avec `z.im = 0` :

    ‖θ̂_λ(z) − Ξ(z.re)‖ ≤ √(weilBand λ)·√(excess_bound λ 0)
                           + fact64UniformConstant 0·fact64_rate λ 0
                           + MX·excess_bound λ 0

Les trois termes tendent vers 0 (`weilBand_sqrt_mul_excess_bound_sqrt_tendsto_zero`,
`fact64_rate_tendsto_zero`, `excess_bound_tendsto_zero`). -/
theorem e3_assembly_bound_real_axis
    (M : ℝ) (hM : 0 ≤ M) (hfact : ∀ lam : ℝ, 1 < lam → (fact64Constant lam (1/4))^2 ≤ M)
    (hexc : Tendsto (fun lam : ℝ => excess lam) atTop (nhds 0))
    (hexc_nonneg : ∀ᶠ lam in atTop, 0 ≤ excess lam) :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ lam in atTop, ∀ z : ℂ, z.im = 0 →
        ‖theta_hat lam z - Complex.ofReal (Xi_function z.re)‖ ≤ δ lam := by
  rcases Xi_complex_exp_type with ⟨MX, τ, hMX, _hτ, hXi⟩
  rcases fact64UniformConstant_spec 0 (by norm_num : |(0 : ℝ)| < 1 / 2) with ⟨hc4, hfact4⟩
  let δ : ℝ → ℝ := fun lam =>
    Real.sqrt (weilBand lam) * Real.sqrt (excess_bound lam 0) +
      fact64UniformConstant 0 * fact64_rate lam 0 +
      MX * excess_bound lam 0
  have hδ : Tendsto δ atTop (nhds 0) := by
    dsimp [δ]
    have hcross : Tendsto (fun lam : ℝ => Real.sqrt (weilBand lam) * Real.sqrt (excess_bound lam 0))
        atTop (nhds 0) :=
      weilBand_sqrt_mul_excess_bound_sqrt_tendsto_zero M hM hfact excess_nonneg
    have hrate : Tendsto (fun lam : ℝ => fact64UniformConstant 0 * fact64_rate lam 0)
        atTop (nhds 0) := by
      simpa using (fact64_rate_tendsto_zero 0 (by norm_num)).const_mul (fact64UniformConstant 0)
    have hexcb : Tendsto (fun lam : ℝ => MX * excess_bound lam 0) atTop (nhds 0) := by
      simpa using (excess_bound_tendsto_zero hexc hexc_nonneg).const_mul MX
    simpa [add_assoc] using hcross.add (hrate.add hexcb)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 1, spectral_gap_lower_bound] with lam hlam hgap
  intro z hz
  have hgap_pos : 0 < spectralGap lam := by linarith
  let c : ℝ := projectionCoeff lam
  have htri := e3_triangle_bound_corrected lam hlam z
  have herr : error_norm lam ≤ Real.sqrt (excess_bound lam 0) := e3_error_bound lam 0 hlam
  have hkhat := hfact4 lam hlam z hz
  have hc_abs : |c| ≤ 1 := by simpa [c] using projectionCoeff_abs_le_one lam
  have hc_nonneg : 0 ≤ c := by simpa [c] using projectionCoeff_nonneg lam
  have hc_le_one : c ≤ 1 := le_trans (le_abs_self c) hc_abs
  have hXi_z : ‖Xi_complex z‖ ≤ MX := by
    have hbound := hXi z
    have hexp : Real.exp (τ * |z.im|) = 1 := by
      have hz0 : |z.im| = 0 := by simp [hz]
      rw [hz0]
      simp
    simpa [hexp] using hbound
  have hXi_re : ‖Complex.ofReal (Xi_function z.re)‖ ≤ MX := by
    have h_eq : Complex.ofReal (Xi_function z.re) = Xi_complex z := by
      have hzr : z = (z.re : ℂ) := by
        apply Complex.ext
        · rfl
        · simpa using hz
      calc
        Complex.ofReal (Xi_function z.re) = Xi_complex (z.re : ℂ) := by
          simpa using (Xi_complex_agrees z.re).symm
        _ = Xi_complex z := congrArg Xi_complex hzr.symm
    simpa [h_eq] using hXi_z
  -- terme 1 : √(weilBand)·e^{π·0·weilBand}·error_norm ≤ √(weilBand)·√(excess_bound)
  have hterm1 : Real.sqrt (weilBand lam) * Real.exp (Real.pi * |z.im| * weilBand lam) * error_norm lam ≤
      Real.sqrt (weilBand lam) * Real.sqrt (excess_bound lam 0) := by
    have hexp : Real.exp (Real.pi * |z.im| * weilBand lam) = 1 := by
      have hz0 : |z.im| = 0 := by simp [hz]
      rw [hz0]
      simp
    have hwb : 0 ≤ Real.sqrt (weilBand lam) := Real.sqrt_nonneg _
    calc
      Real.sqrt (weilBand lam) * Real.exp (Real.pi * |z.im| * weilBand lam) * error_norm lam
          = Real.sqrt (weilBand lam) * error_norm lam := by rw [hexp]; ring
      _   ≤ Real.sqrt (weilBand lam) * Real.sqrt (excess_bound lam 0) :=
            mul_le_mul_of_nonneg_left herr hwb
  -- terme 2 : c·k̂ − Ξ = c·(k̂−Ξ) + (c−1)·Ξ
  have hfc_nonneg : 0 ≤ fact64UniformConstant 0 * fact64_rate lam 0 := by
    have hlam0 : 0 < lam := by linarith
    have hrate_nonneg : 0 ≤ fact64_rate lam 0 := by
      rw [fact64_rate]
      apply mul_nonneg
      · exact Real.rpow_nonneg (le_of_lt hlam0) _
      · exact inv_nonneg.mpr (by norm_num : 0 ≤ (1 : ℝ) - 2 * (0 : ℝ))
    exact mul_nonneg (le_of_lt hc4) hrate_nonneg
  have hA : ‖(c : ℂ) * (khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re))‖ ≤
      fact64UniformConstant 0 * fact64_rate lam 0 := by
    calc
      ‖(c : ℂ) * (khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re))‖
          = ‖(c : ℂ)‖ * ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ :=
              Complex.norm_mul _ _
      _   = |c| * ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs]
      _   ≤ |c| * (fact64UniformConstant 0 * fact64_rate lam 0) :=
              mul_le_mul_of_nonneg_left hkhat (abs_nonneg c)
      _   ≤ 1 * (fact64UniformConstant 0 * fact64_rate lam 0) :=
              mul_le_mul_of_nonneg_right hc_abs hfc_nonneg
      _   = fact64UniformConstant 0 * fact64_rate lam 0 := by ring
  have hB : ‖((c : ℂ) - 1) * Complex.ofReal (Xi_function z.re)‖ ≤ MX * excess_bound lam 0 := by
    have hnorm : ‖((c : ℂ) - 1) * Complex.ofReal (Xi_function z.re)‖ =
        |c - 1| * ‖Complex.ofReal (Xi_function z.re)‖ := by
      rw [show (c : ℂ) - 1 = Complex.ofReal (c - 1) by
        rw [Complex.ofReal_sub]; norm_num]
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖((c : ℂ) - 1) * Complex.ofReal (Xi_function z.re)‖
          = |c - 1| * ‖Complex.ofReal (Xi_function z.re)‖ := hnorm
      _   = (1 - c) * ‖Complex.ofReal (Xi_function z.re)‖ := by
              rw [abs_of_nonpos (sub_nonpos.mpr hc_le_one), neg_sub]
      _   ≤ (1 - c) * MX := mul_le_mul_of_nonneg_left hXi_re (sub_nonneg.mpr hc_le_one)
      _   ≤ excess_bound lam 0 * MX := by
              exact mul_le_mul_of_nonneg_right
                (by simpa [c] using projectionCoeff_one_sub_le_excess_bound lam hlam hgap_pos)
                (le_of_lt hMX)
      _   = MX * excess_bound lam 0 := by ring
  have hcross : ‖(c : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤
      fact64UniformConstant 0 * fact64_rate lam 0 + MX * excess_bound lam 0 := by
    have hdec : (c : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re) =
        (c : ℂ) * (khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)) +
        ((c : ℂ) - 1) * Complex.ofReal (Xi_function z.re) := by ring
    calc
      ‖(c : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖
          = ‖(c : ℂ) * (khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)) +
              ((c : ℂ) - 1) * Complex.ofReal (Xi_function z.re)‖ := by rw [hdec]
      _   ≤ ‖(c : ℂ) * (khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re))‖ +
              ‖((c : ℂ) - 1) * Complex.ofReal (Xi_function z.re)‖ := by
              apply norm_add_le
      _   ≤ fact64UniformConstant 0 * fact64_rate lam 0 + MX * excess_bound lam 0 :=
              add_le_add hA hB
  calc
    ‖theta_hat lam z - Complex.ofReal (Xi_function z.re)‖
        ≤ Real.sqrt (weilBand lam) * Real.exp (Real.pi * |z.im| * weilBand lam) * error_norm lam +
            ‖(projectionCoeff lam : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ :=
            htri
    _   ≤ Real.sqrt (weilBand lam) * Real.sqrt (excess_bound lam 0) +
            ‖(projectionCoeff lam : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by
            exact add_le_add hterm1 (le_refl _)
    _   ≤ Real.sqrt (weilBand lam) * Real.sqrt (excess_bound lam 0) +
            ‖(c : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by
            exact add_le_add (le_refl _) (by simpa [c])
    _   ≤ Real.sqrt (weilBand lam) * Real.sqrt (excess_bound lam 0) +
            (fact64UniformConstant 0 * fact64_rate lam 0 + MX * excess_bound lam 0) :=
            add_le_add (le_refl _) hcross
    _   = δ lam := by dsimp [δ]; ring





/-- **Théorème (câblage final — `θ̂_λ → Ξ` sur la sous-bande, 0 `sorry`).** Assemble toute la chaîne
du Stage 4 pour dériver la convergence uniforme `θ̂_λ → Xi_complex` sur la sous-bande fermée
`{z | 0 ≤ z.im ≤ β}` (pour `0 < β < 1/2`) à partir des axiomes documentés :

1. `excess → 0` (`excess_tendsto_zero` avec `α = 1/4` + `fact64Constant_uniform` + `excess_nonneg`) ;
2. `√(weilBand)·√(excess_bound) → 0` et `fact64_rate λ 0 → 0` (`fact64_rate_tendsto_zero`) ;
3. borne d'assemblage **λ-dépendante** sur l'axe réel (`e3_assembly_bound_real_axis`) ⟹ `δ λ → 0` ;
4. type exponentiel uniforme (`theta_hat_paley_wiener_uniform`) ;
5. recollement (`theta_hat_converges_Xi_on_strip`).

La demi-bande inférieure s'obtient par parité (`θ̂_λ` et `Ξ` paires). C'est le théorème dérivé qui
**remplace** l'`axiom theta_hat_converges_Xi` (E3Convergence.lean) sur les compacts de la bande. -/
theorem theta_hat_converges_Xi_derived
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop
      {z : ℂ | 0 ≤ z.im ∧ z.im ≤ β} := by
  -- 1. décroissance de l'excès (α = 1/4).
  rcases fact64Constant_uniform with ⟨M, hM, hfact⟩
  have hexc : Tendsto (fun lam : ℝ => excess lam) atTop (nhds 0) :=
    excess_tendsto_zero (1 / 4) (by norm_num) (by norm_num) M hM hfact excess_nonneg
  have hexc_nonneg_eventual : ∀ᶠ lam in atTop, 0 ≤ excess lam := by
    filter_upwards [Filter.eventually_gt_atTop 1] with lam hlam
    exact excess_nonneg lam hlam
  -- 2. borne d'assemblage CORRECTE sur l'axe réel ⟹ δ λ → 0 + borne.
  rcases e3_assembly_bound_real_axis M hM hfact hexc hexc_nonneg_eventual with ⟨δ, hδ, hb⟩
  -- 3. borne sur l'axe réel, transférée contre `Xi_complex`.
  have hbounds : ∀ᶠ lam in atTop, ∀ x : ℝ, ‖theta_hat lam (x : ℂ) - Xi_complex (x : ℂ)‖ ≤ δ lam := by
    filter_upwards [hb] with lam hlam
    intro x
    have hb_x := hlam (x : ℂ) (by simp)
    have hb_x' : ‖theta_hat lam (x : ℂ) - Complex.ofReal (Xi_function x)‖ ≤ δ lam := by
      simpa using hb_x
    have h_eq : Complex.ofReal (Xi_function x) = Xi_complex (x : ℂ) := by
      simpa using (Xi_complex_agrees x).symm
    simpa [h_eq] using hb_x'
  -- 4. type exponentiel uniforme.
  rcases theta_hat_paley_wiener_uniform with ⟨M₂, τ, hM₂, _hτ, h_exp⟩
  -- 5. choix de `α` (β < α < 1/2).
  let α : ℝ := (β + 1 / 2) / 2
  have hα : 0 < α := by dsimp [α]; nlinarith [hβ0]
  have hβα : β < α := by dsimp [α]; nlinarith [hβ1]
  -- 6. recollement sur la sous-bande.
  exact theta_hat_converges_Xi_on_strip δ hδ hbounds M₂ τ hM₂ h_exp α β hα hβ0 hβα

/-- **Théorème (convergence dérivée, bande complète — 0 `sorry`).** Version pleine bande de
`theta_hat_converges_Xi_derived` : `θ̂_λ → Xi_complex` uniformément sur `{|z.im| ≤ β}` (`0 < β < 1/2`). -/
theorem theta_hat_converges_Xi_derived_full
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    TendstoUniformlyOn (fun lam : ℝ => theta_hat lam) Xi_complex atTop {z : ℂ | |z.im| ≤ β} := by
  rcases fact64Constant_uniform with ⟨M, hM, hfact⟩
  have hexc : Tendsto (fun lam : ℝ => excess lam) atTop (nhds 0) :=
    excess_tendsto_zero (1 / 4) (by norm_num) (by norm_num) M hM hfact excess_nonneg
  have hexc_nonneg_eventual : ∀ᶠ lam in atTop, 0 ≤ excess lam := by
    filter_upwards [Filter.eventually_gt_atTop 1] with lam hlam
    exact excess_nonneg lam hlam
  rcases e3_assembly_bound_real_axis M hM hfact hexc hexc_nonneg_eventual with ⟨δ, hδ, hb⟩
  have hbounds : ∀ᶠ lam in atTop, ∀ x : ℝ, ‖theta_hat lam (x : ℂ) - Xi_complex (x : ℂ)‖ ≤ δ lam := by
    filter_upwards [hb] with lam hlam
    intro x
    have hb_x := hlam (x : ℂ) (by simp)
    have hb_x' : ‖theta_hat lam (x : ℂ) - Complex.ofReal (Xi_function x)‖ ≤ δ lam := by
      simpa using hb_x
    have h_eq : Complex.ofReal (Xi_function x) = Xi_complex (x : ℂ) := by
      simpa using (Xi_complex_agrees x).symm
    simpa [h_eq] using hb_x'
  rcases theta_hat_paley_wiener_uniform with ⟨M₂, τ, hM₂, _hτ, h_exp⟩
  let α : ℝ := (β + 1 / 2) / 2
  have hα : 0 < α := by dsimp [α]; nlinarith [hβ0]
  have hβα : β < α := by dsimp [α]; nlinarith [hβ1]
  exact theta_hat_converges_Xi_on_full_band δ hδ hbounds M₂ τ hM₂ h_exp α β hα hβ0 hβα

end ThetaHatConvergence
