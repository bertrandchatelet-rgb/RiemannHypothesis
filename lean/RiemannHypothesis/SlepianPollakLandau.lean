/-
# SlepianPollakLandau.lean — Voie B : briques prolates de Fact 6.4

Les objets prolates (`prolateBandEdge`, `concentrationOperator`, `prolateEigenvalue`, `k_lam_prolate`,
`fact64_rate`, …) sont dans `Defs.lean` ; les axiomes S-P-L / Landau–Widom et la chaîne
`fact64_*` uniforme sont dans `Axioms.lean`. Ce fichier conserve les **lemmes purs** (auto-adjonction,
intégrabilité Hermite) et les **théorèmes dérivés** (`fact64_convergence_klam_to_Xi_prolate`,
le trois-lignes de Hadamard, la propagation Paley–Wiener).
-/

import RiemannHypothesis.Axioms

open Real
open Complex
open MeasureTheory
open Filter

/-! ### Auto-adjonction de l'opérateur de concentration -/

/-- Le noyau de concentration est **symétrique** : `sin(c(x−y))/(π(x−y)) = sin(c(y−x))/(π(y−x))`. -/
lemma concentrationKernel_symm (c : ℝ) (x y : ℝ) :
    concentrationKernel c x y = concentrationKernel c y x := by
  unfold concentrationKernel
  have h1 : c * (y - x) = -(c * (x - y)) := by ring
  have h2 : Real.pi * (y - x) = -(Real.pi * (x - y)) := by ring
  rw [h1, Real.sin_neg, h2]
  field_simp

/-- Le noyau est **borné** : `|sin(c(x−y))/(π(x−y))| ≤ |c|/π`. -/
lemma concentrationKernel_bounded (c : ℝ) (x y : ℝ) :
    |concentrationKernel c x y| ≤ |c| / Real.pi := by
  unfold concentrationKernel
  by_cases hxy : x = y
  · subst y
    norm_num [div_zero]
    positivity
  · calc
      |Real.sin (c * (x - y)) / (Real.pi * (x - y))|
          = |Real.sin (c * (x - y))| / |Real.pi * (x - y)| := by rw [abs_div]
      _ ≤ |c * (x - y)| / |Real.pi * (x - y)| := by
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_abs (x := c * (x - y))) (abs_nonneg _)
      _ = |c| / Real.pi := by
        have hxy' : |x - y| ≠ 0 := by
          intro h
          exact hxy (sub_eq_zero.mp (abs_eq_zero.mp h))
        rw [abs_mul, abs_mul, abs_of_nonneg Real.pi_pos.le]
        field_simp [hxy', ne_of_gt Real.pi_pos]

/-- Le produit scalaire d'intervalle coïncide avec l'intégrale de mesure sur la boîte. -/
lemma concentrationInner_eq_box (f g : ℝ → ℝ) :
    concentrationInner f g = ∫ x : ℝ, f x * g x ∂boxMeasure := by
  unfold concentrationInner
  have hneg : (-1 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_of_le hneg]

/-- L'opérateur d'intervalle coïncide avec l'intégrale de mesure sur la boîte. -/
lemma concentrationOperator_eq_box (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    concentrationOperator c f x = ∫ y : ℝ, concentrationKernel c x y * f y ∂boxMeasure := by
  unfold concentrationOperator
  have hneg : (-1 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_of_le hneg]

/-- **Auto-adjonction de l'opérateur de concentration** : `⟨K_c f, g⟩ = ⟨f, K_c g⟩`. -/
theorem concentrationOperator_selfAdjoint (c : ℝ) (f g : ℝ → ℝ)
    (hfg : MeasureTheory.Integrable (Function.uncurry
      (fun x y : ℝ => concentrationKernel c x y * f y * g x)) (boxMeasure.prod boxMeasure)) :
    concentrationInner (concentrationOperator c f) g = concentrationInner f (concentrationOperator c g) := by
  rw [concentrationInner_eq_box, concentrationInner_eq_box]
  have h1 : (∫ x : ℝ, concentrationOperator c f x * g x ∂boxMeasure) =
      (∫ x : ℝ, (∫ y : ℝ, concentrationKernel c x y * f y ∂boxMeasure) * g x ∂boxMeasure) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [concentrationOperator_eq_box]
  have h2 : (∫ x : ℝ, f x * concentrationOperator c g x ∂boxMeasure) =
      (∫ x : ℝ, f x * (∫ y : ℝ, concentrationKernel c x y * g y ∂boxMeasure) ∂boxMeasure) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [concentrationOperator_eq_box]
  rw [h1, h2]
  have h3 : (∫ x : ℝ, (∫ y : ℝ, concentrationKernel c x y * f y ∂boxMeasure) * g x ∂boxMeasure) =
      (∫ x : ℝ, ∫ y : ℝ, concentrationKernel c x y * f y * g x ∂boxMeasure ∂boxMeasure) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [integral_mul_const]
  have h4 : (∫ x : ℝ, f x * (∫ y : ℝ, concentrationKernel c x y * g y ∂boxMeasure) ∂boxMeasure) =
      (∫ x : ℝ, ∫ y : ℝ, f x * (concentrationKernel c x y * g y) ∂boxMeasure ∂boxMeasure) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [integral_const_mul]
  rw [h3, h4]
  rw [MeasureTheory.integral_integral_swap hfg]
  change (∫ y : ℝ, ∫ x : ℝ, concentrationKernel c x y * f y * g x ∂boxMeasure ∂boxMeasure) =
    (∫ y : ℝ, ∫ x : ℝ, f y * (concentrationKernel c y x * g x) ∂boxMeasure ∂boxMeasure)
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [concentrationKernel_symm c x y]
  ring

/-! ### Intégrabilité pour les fonctions de Hermite -/

/-- Le polynôme de Hermite `H_n` est continu (récurrence polynomiale). -/
@[fun_prop]
lemma hermitePolynomial_continuous (n : ℕ) : Continuous (hermitePolynomial n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [hermitePolynomial]; fun_prop
    | succ n =>
      cases n with
      | zero => simp [hermitePolynomial]; fun_prop
      | succ m =>
        have h₁ : Continuous (hermitePolynomial (m + 1)) := ih (m + 1) (by omega)
        have hm : Continuous (hermitePolynomial m) := ih m (by omega)
        change Continuous (fun x : ℝ => 2 * x * hermitePolynomial (m + 1) x - 2 * ((m : ℝ) + 1) * hermitePolynomial m x)
        fun_prop

/-- La fonction de Hermite `h_i` est continue. -/
lemma hermiteFunction_continuous (i : ℕ) : Continuous (hermiteFunction i) := by
  unfold hermiteFunction
  fun_prop

/-- La fonction de Hermite `h_i` est bornée sur `(−1, 1]`. -/
lemma hermiteFunction_bounded_on_Ioc (i : ℕ) : ∃ M : ℝ, ∀ x ∈ Set.Ioc (-1 : ℝ) 1, |hermiteFunction i x| ≤ M := by
  have hcont : ContinuousOn (fun x : ℝ => |hermiteFunction i x|) (Set.uIcc (-1 : ℝ) 1) :=
    (hermiteFunction_continuous i).continuousOn.norm
  have hne : (Set.uIcc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num [Set.mem_uIcc]⟩
  rcases IsCompact.exists_isMaxOn (isCompact_uIcc (a := (-1 : ℝ)) (b := 1)) hne hcont with
    ⟨x₀, hx₀, hmax⟩
  refine ⟨|hermiteFunction i x₀|, ?_⟩
  intro x hx
  have hxu : x ∈ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.mem_uIcc]
    left
    rw [Set.mem_Ioc] at hx
    exact ⟨le_of_lt hx.1, hx.2⟩
  exact hmax hxu

/-- Le noyau `(x, y) ↦ sin(c(x−y))/(π(x−y))` est mesurable (Borel). -/
lemma concentrationKernel_measurable (c : ℝ) : Measurable (fun p : ℝ × ℝ => concentrationKernel c p.1 p.2) := by
  unfold concentrationKernel
  have hsub : Continuous (fun p : ℝ × ℝ => c * (p.1 - p.2)) :=
    continuous_const.mul (continuous_fst.sub continuous_snd)
  have hsin : Measurable (fun p : ℝ × ℝ => Real.sin (c * (p.1 - p.2))) :=
    continuous_sin.measurable.comp hsub.measurable
  have hpi : Measurable (fun p : ℝ × ℝ => Real.pi * (p.1 - p.2)) :=
    (continuous_const.mul (continuous_fst.sub continuous_snd)).measurable
  exact hsin.div hpi

/-- L'intégrande `(x, y) ↦ sin(c(x−y))/(π(x−y))·h_i(x)·h_j(y)` est intégrable sur la boîte. -/
theorem concentrationIntegrand_integrable (c : ℝ) (i j : ℕ) :
    MeasureTheory.Integrable (Function.uncurry
      (fun x y : ℝ => concentrationKernel c x y * hermiteFunction i y * hermiteFunction j x))
      (boxMeasure.prod boxMeasure) := by
  rcases hermiteFunction_bounded_on_Ioc i with ⟨Mi, hMi⟩
  rcases hermiteFunction_bounded_on_Ioc j with ⟨Mj, hMj⟩
  let F : ℝ × ℝ → ℝ := fun p => concentrationKernel c p.1 p.2 * hermiteFunction i p.2 * hermiteFunction j p.1
  let s : Set (ℝ × ℝ) := Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1
  have hFmeas : Measurable F := by
    dsimp [F]
    exact Measurable.mul (Measurable.mul (concentrationKernel_measurable c)
      ((hermiteFunction_continuous i).measurable.comp measurable_snd))
      ((hermiteFunction_continuous j).measurable.comp measurable_fst)
  have hmble : MeasureTheory.AEStronglyMeasurable F (volume.prod volume) := hFmeas.aestronglyMeasurable
  have hmeas : MeasurableSet {a | ‖F a‖ ≤ (|c| / Real.pi) * Mi * Mj} :=
    measurableSet_le hFmeas.norm measurable_const
  have hbdd : ∀ᵐ a ∂((volume.prod volume).restrict s), ‖F a‖ ≤ (|c| / Real.pi) * Mi * Mj := by
    rw [MeasureTheory.ae_restrict_iff hmeas]
    apply MeasureTheory.ae_of_all
    intro p hp
    have hK : |concentrationKernel c p.1 p.2| ≤ |c| / Real.pi := concentrationKernel_bounded c p.1 p.2
    have hi : |hermiteFunction i p.2| ≤ Mi := hMi p.2 (Set.mem_prod.mp hp).2
    have hj : |hermiteFunction j p.1| ≤ Mj := hMj p.1 (Set.mem_prod.mp hp).1
    have h0i : 0 ≤ |hermiteFunction i p.2| := abs_nonneg _
    have h0j : 0 ≤ |hermiteFunction j p.1| := abs_nonneg _
    have h0c : 0 ≤ |c| / Real.pi := div_nonneg (abs_nonneg _) Real.pi_pos.le
    calc
      ‖F p‖ = |concentrationKernel c p.1 p.2| * |hermiteFunction i p.2| * |hermiteFunction j p.1| := by
        simp [F]
      _ ≤ (|c| / Real.pi) * Mi * Mj := by
        exact mul_le_mul (mul_le_mul hK hi h0i h0c) hj h0j (mul_nonneg h0c (le_trans h0i hi))
  have hfinite : (volume.prod volume) s ≠ ⊤ := by
    dsimp [s]
    rw [MeasureTheory.Measure.prod_prod]
    norm_num [Real.volume_Ioc]
  have hInt : MeasureTheory.IntegrableOn F s (volume.prod volume) :=
    MeasureTheory.Measure.integrableOn_of_bounded hfinite hmble hbdd
  have hInt' : MeasureTheory.Integrable F ((volume.prod volume).restrict s) := hInt.integrable
  change MeasureTheory.Integrable (Function.uncurry
      (fun x y : ℝ => concentrationKernel c x y * hermiteFunction i y * hermiteFunction j x))
      ((volume.prod volume).restrict s) at hInt'
  convert hInt' using 1
  dsimp [s, boxMeasure]
  rw [MeasureTheory.Measure.prod_restrict (Set.Ioc (-1 : ℝ) 1) (Set.Ioc (-1 : ℝ) 1)]

/-- Le produit scalaire `concentrationInner` est symétrique. -/
lemma concentrationInner_symm (f g : ℝ → ℝ) : concentrationInner f g = concentrationInner g f := by
  unfold concentrationInner
  congr 1
  funext x
  ring

/-- **Symétrie `⟨K_c h_i, h_j⟩ = ⟨K_c h_j, h_i⟩`**. -/
theorem concentrationInner_K_symm (c : ℝ) (i j : ℕ) :
    concentrationInner (concentrationOperator c (hermiteFunction i)) (hermiteFunction j) =
      concentrationInner (concentrationOperator c (hermiteFunction j)) (hermiteFunction i) := by
  calc
    concentrationInner (concentrationOperator c (hermiteFunction i)) (hermiteFunction j)
        = concentrationInner (hermiteFunction i) (concentrationOperator c (hermiteFunction j)) :=
          concentrationOperator_selfAdjoint c (hermiteFunction i) (hermiteFunction j)
            (concentrationIntegrand_integrable c i j)
    _ = concentrationInner (concentrationOperator c (hermiteFunction j)) (hermiteFunction i) :=
          concentrationInner_symm (hermiteFunction i) (concentrationOperator c (hermiteFunction j))

/-! ### Taux et théorèmes dérivés -/

/-- Le taux de Fact 6.4 tend vers 0. -/
theorem fact64_rate_tendsto_zero (α : ℝ) (hα : |α| < 1 / 2) :
    Tendsto (fun lam : ℝ => fact64_rate lam α) Filter.atTop (nhds 0) := by
  unfold fact64_rate
  have hpos : 0 < 1 / 2 + α := by
    have h : -(1 / 2) < α := (abs_lt.mp hα).1
    linarith
  have hpow : Tendsto (fun lam : ℝ => lam ^ (-(1/2 + α))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hpos
  have hpow' : Tendsto (fun lam : ℝ => lam ^ (-1/2 - α)) atTop (nhds 0) := by
    have hcongr : (fun lam : ℝ => lam ^ (-1/2 - α)) = (fun lam => lam ^ (-(1/2 + α))) := by
      funext lam
      congr 1
      ring
    rw [hcongr]
    exact hpow
  simpa using hpow'.mul_const ((1 - 2 * α)⁻¹)

/-- **Pont Fourier–spectral ponctuel — DÉRIVÉ.** -/
theorem prolateGapNorm_bridge (c : ℝ) (n : ℕ) (lam : ℝ) (hlam : lam > 1) (α : ℝ) (hα : |α| < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.im = α →
      prolateGapNorm lam hlam z ≤ C * (1 - prolateEigenvalue n c) ^ (1/2 : ℝ) := by
  rcases prolateGapNorm_bridge_uniform n α hα with ⟨C, hC, hb⟩
  exact ⟨C, hC, fun z hz => hb lam hlam c z hz⟩

/-- **gap — ponctuel en `λ`, DÉRIVÉ.** -/
theorem fact64_gap_rate (lam : ℝ) (hlam : lam > 1) (α : ℝ) (hα : |α| < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.im = α →
      prolateGapNorm lam hlam z ≤ C * fact64_rate lam α := by
  rcases fact64_gap_rate_uniform α hα with ⟨C, hC, hgap⟩
  exact ⟨C, hC, fun z hz => hgap lam hlam z hz⟩

/-- **queue — ponctuel en `λ`, DÉRIVÉ.** -/
theorem fact64_tail_rate (lam : ℝ) (hlam : lam > 1) (α : ℝ) (hα : |α| < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.im = α →
      prolateTailNorm lam hlam z ≤ C * fact64_rate lam α := by
  rcases fact64_tail_rate_uniform α hα with ⟨C, hC, htail⟩
  exact ⟨C, hC, fun z hz => htail lam hlam z hz⟩

/-! ### Le théorème Fact 6.4 (version prolate), prouvé à partir des axiomes -/

/-- **Fact 6.4 (version prolate).** -/
theorem fact64_convergence_klam_to_Xi_prolate (lam : ℝ) (hlam : lam > 1) (α : ℝ) (hα : |α| < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, z.im = α →
      ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤
        c * fact64_rate lam α := by
  rcases fact64_tail_rate lam hlam α hα with ⟨C₁, hC₁, htail⟩
  rcases fact64_gap_rate lam hlam α hα with ⟨C₂, hC₂, hgap⟩
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro z hz
  have hchain := fact64_chain lam hlam z
  calc
    ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖
        ≤ prolateGapNorm lam hlam z + prolateTailNorm lam hlam z := hchain
    _   ≤ C₂ * fact64_rate lam α + C₁ * fact64_rate lam α := add_le_add (hgap z hz) (htail z hz)
    _   = (C₁ + C₂) * fact64_rate lam α := by ring

/-! ### Le lemme trois-lignes de Hadamard (B2) — PROUVÉ -/

/-- **Théorème des trois droites de Hadamard (B2, version horizontale — PROUVÉ).** -/
theorem fact64_three_lines_holo (f : ℂ → ℂ) {δ M' α t C : ℝ}
    (hf : Differentiable ℂ f)
    (hα : 0 < α) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h_real : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ δ)
    (h_top : ∀ z : ℂ, z.im = α → ‖f z‖ ≤ M')
    (hC : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ α → ‖f z‖ ≤ C) :
    ∀ z : ℂ, z.im = t * α → ‖f z‖ ≤ δ ^ (1 - t) * M' ^ t := by
  intro z hz
  set g : ℂ → ℂ := fun w => f (I * w) with hg_def
  have hg_diff : Differentiable ℂ g :=
    hf.comp (differentiable_id.const_mul I)
  set w : ℂ := -I * z with hw_def
  have hIw : I * w = z := by
    rw [hw_def, ← mul_assoc]
    have hII : I * (-I) = 1 := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hII, one_mul]
  have hw_re : w.re = t * α := by
    rw [hw_def, neg_mul, Complex.neg_re, Complex.I_mul_re, hz, neg_neg]
  have hw_mem : w ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 α := by
    rw [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc, hw_re]
    exact ⟨mul_nonneg ht0 (le_of_lt hα), by nlinarith [le_of_lt hα]⟩
  have hd : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip 0 α) :=
    hg_diff.diffContOnCl
  have hB : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 α) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hu
    simp only [Function.comp_apply, hg_def]
    exact hC (I * u) (by rw [Complex.I_mul_im]; exact hu.1)
      (by rw [Complex.I_mul_im]; exact hu.2)
  have ha : ∀ u ∈ re ⁻¹' ({0} : Set ℝ), ‖g u‖ ≤ δ := by
    intro u hu
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hu
    simp only [hg_def]
    have h_im : (I * u).im = 0 := by rw [Complex.I_mul_im, hu]
    have hcast : (I * u) = (((I * u).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [h_im]
    rw [hcast]
    exact h_real _
  have hb : ∀ u ∈ re ⁻¹' ({α} : Set ℝ), ‖g u‖ ≤ M' := by
    intro u hu
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hu
    simp only [hg_def]
    exact h_top (I * u) (by rw [Complex.I_mul_im, hu])
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := g) (l := 0) (u := α) (a := δ) (b := M') hα hw_mem hd hB ha hb
  have hexp : t * α / α = t := by
    field_simp
  simpa [hg_def, hIw, hw_re, hexp] using key

/-- **B2 (spécialisation PROUVÉE).** -/
theorem fact64_three_lines_exp (f : ℂ → ℂ) (δ M τ α t : ℝ)
    (hf : Differentiable ℂ f)
    (_hδ : 0 ≤ δ) (hM : 0 ≤ M) (hα : 0 < α) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h_real : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ δ)
    (h_exp : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (τ * |z.im|)) :
    ∀ z : ℂ, z.im = t * α → ‖f z‖ ≤ δ^(1 - t) * (M * Real.exp (τ * α))^t := by
  refine fact64_three_lines_holo (C := M * Real.exp (|τ| * α)) f hf hα ht0 ht1 h_real ?_ ?_
  · intro z hz
    have hz_abs : |z.im| = α := by
      rw [hz]
      exact abs_of_nonneg (le_of_lt hα)
    calc
      ‖f z‖ ≤ M * Real.exp (τ * |z.im|) := h_exp z
      _     = M * Real.exp (τ * α) := by rw [hz_abs]
  · intro z h0 hαz
    have h_abs : |z.im| ≤ α := by
      rw [abs_of_nonneg h0]
      exact hαz
    have hτ_le : τ * |z.im| ≤ |τ| * α := by
      calc τ * |z.im| ≤ |τ| * |z.im| :=
            mul_le_mul_of_nonneg_right (le_abs_self τ) (abs_nonneg z.im)
        _ ≤ |τ| * α := mul_le_mul_of_nonneg_left h_abs (abs_nonneg τ)
    calc
      ‖f z‖ ≤ M * Real.exp (τ * |z.im|) := h_exp z
      _ ≤ M * Real.exp (|τ| * α) := by
            apply mul_le_mul_of_nonneg_left _ hM
            exact Real.exp_le_exp.mpr hτ_le

/-- **B2 intégré à la chaîne.** -/
theorem fact64_uniform_on_line (lam : ℝ) (hlam : lam > 1) (δ M τ α t : ℝ)
    (hf : Differentiable ℂ (fun z : ℂ =>
      khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)))
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hα : 0 < α) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h_real : ∀ x : ℝ,
      ‖khat_lam_prolate lam hlam (x : ℂ) - Complex.ofReal (Xi_function x)‖ ≤ δ)
    (h_exp : ∀ z : ℂ,
      ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤
        M * Real.exp (τ * |z.im|)) :
    ∀ z : ℂ, z.im = t * α →
      ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤
        δ^(1 - t) * (M * Real.exp (τ * α))^t := by
  exact fact64_three_lines_exp
    (fun z : ℂ => khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re))
    δ M τ α t hf hδ hM hα ht0 ht1 h_real h_exp

/-! ### Paley–Wiener : propagation prouvée -/

/-- **B2 + Paley–Wiener : propagation de l'axe réel à la ligne `ℑz = t·α`.** -/
theorem fact64_real_to_line (lam : ℝ) (hlam : lam > 1) (δ α t : ℝ)
    (hf : Differentiable ℂ (fun z : ℂ =>
      khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)))
    (hδ : 0 ≤ δ) (hα : 0 < α) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h_real : ∀ x : ℝ, ‖khat_lam_prolate lam hlam (x : ℂ) - Complex.ofReal (Xi_function x)‖ ≤ δ) :
    ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧
      ∀ z : ℂ, z.im = t * α →
        ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤
          δ^(1 - t) * (M * Real.exp (τ * α))^t := by
  rcases paley_wiener_type lam hlam with ⟨M, τ, hM, hτ, h_exp⟩
  refine ⟨M, τ, hM, hτ, ?_⟩
  exact fact64_uniform_on_line lam hlam δ M τ α t hf hδ (le_of_lt hM) hα ht0 ht1 h_real h_exp

/-! ### Décroissance du taux -/

/-- **Théorème (PROUVÉ).** Le taux de Fact 6.4 tend vers 0. -/
theorem tendsto_fact64_rate_atTop (α : ℝ) (hα : -1/2 < α) :
    Tendsto (fun lam : ℝ => fact64_rate lam α) atTop (nhds 0) := by
  have hpos : 0 < 1/2 + α := by linarith
  have hpow : Tendsto (fun lam : ℝ => lam ^ (-1/2 - α)) atTop (nhds 0) := by
    convert tendsto_rpow_neg_atTop hpos using 1
    ext lam
    congr 1
    ring
  simpa [fact64_rate, mul_zero] using hpow.mul_const (1 - 2 * α)⁻¹
