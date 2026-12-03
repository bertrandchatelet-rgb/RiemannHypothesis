/-
# ArgumentPrinciple.lean — Principe de l'argument (DÉCLARÉ) et réduction de Rouché

Mathlib (v4.34.0-rc2) n'a ni nombre d'enroulement, ni principe de l'argument, ni Rouché. On
déclare le PRINCIPE DE L'ARGUMENT sous sa forme « stabilité du comptage de zéros » comme l'axiome
classique SOUS-JACENT, et on PROUVE que Rouché (donc Hurwitz, cf. `Hurwitz.lean`) en découle.

Forme « stabilité » : si `f` et `g` sont holomorphes sur le disque fermé et `|g−f| < |f|` sur le
bord, alors `f` et `g` ont le MÊME nombre de zéros (avec multiplicité) dans le disque — les
chemins `f∘γ` et `g∘γ` sont homotopes dans `ℂ\{0}` (le segment `(1−t)f + t g` ne s'annule pas :
`|(1−t)f + tg| ≥ |f| − t·|g−f| > 0`), et le nombre d'enroulement est invariant par homotopie.

La chaîne complète est donc : **Hurwitz ⟸ Rouché ⟸ principe de l'argument** — le SEUL axiome
classique restant pour le pas Hurwitz est le principe de l'argument (dont la preuve exige les
nombres d'enroulement, absent de Mathlib : chantier à part).
-/

import Mathlib

open Complex
open Filter
open Set
open scoped Topology
open scoped Uniformity

set_option maxHeartbeats 1000000


noncomputable section

/-! ### 1. Le comptage de zéros et le principe de l'argument (DÉCLARÉS) -/

/-- Le nombre de zéros (comptés avec multiplicité) de `f` dans le disque ouvert `‖z−z₀‖ < r`,
défini comme la somme finie des ordres d'annulation (le diviseur méromorphe) aux points du disque.
Pour `f` holomorphe sur un voisinage du disque fermé, le support est fini (voir
`finite_support_divisor_of_analyticOnNhd`). -/
noncomputable def zeroCount (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) : ℕ :=
  ∑ᶠ u : ℂ, (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u).toNat

/-- Le nombre d'enroulement (COMPLEXE) de `f` restreinte au cercle `‖z−z₀‖ = r`, autour de 0 :
`(1/2πi) ∮ f'(z)/f(z) dz`. Par le principe de l'argument, c'est un entier (le nombre de zéros,
avec multiplicité). -/
noncomputable def windingNumberComplex (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (fun z => deriv f z / f z) z₀ r

/-- Le nombre d'enroulement (ENTIER) de `f` restreinte au cercle `‖z−z₀‖ = r`, autour de 0 :
c'est le nombre de zéros (par le principe de l'argument). -/
noncomputable def windingNumber (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) : ℤ :=
  (zeroCount f z₀ r : ℤ)

/-- **Lemme (PROUVÉ).** La règle de la puissance : `((w−a)^m)' = m·(z−a)^(m−1)`. C'est le cœur
algébrique du calcul de résidu (le facteur `m` de la multiplicité). -/
lemma deriv_pow_sub (a : ℂ) (m : ℕ) (z : ℂ) :
    deriv (fun w => (w - a) ^ m) z = (m : ℂ) * (z - a) ^ (m - 1) := by
  change deriv ((fun w : ℂ => w - a) ^ m) z = (m : ℂ) * (z - a) ^ (m - 1)
  have hdiff : DifferentiableAt ℂ (fun w : ℂ => w - a) z := by fun_prop
  rw [deriv_pow hdiff m]
  have hd : deriv (fun w : ℂ => w - a) z = 1 := by
    simp [deriv_sub, deriv_id'']
  rw [hd]
  ring

/-- **Lemme (PROUVÉ).** La dérivée logarithmique du produit `(z−a)^m · g` se décompose :
`((z−a)^m g)' / ((z−a)^m g) = m/(z−a) + g'/g`. C'est la règle du produit, le cœur du résidu. -/
lemma deriv_div_eq_of_mul_pow (a : ℂ) (m : ℕ) (g : ℂ → ℂ) (z : ℂ) (hz : z ≠ a) (hgz : g z ≠ 0)
    (hg : DifferentiableAt ℂ g z) :
    deriv ((fun w => (w - a) ^ m) * g) z / ((z - a) ^ m * g z) =
      (m : ℂ) * (z - a)⁻¹ + deriv g z / g z := by
  have hdiff1 : DifferentiableAt ℂ (fun w => (w - a) ^ m) z := by fun_prop
  rw [deriv_mul hdiff1 hg]
  rw [deriv_pow_sub a m z]
  field_simp [sub_ne_zero.mpr hz, hgz]
  cases m with
  | zero => ring
  | succ n =>
      rw [pow_succ]
      norm_num
      ring

/-- **Lemme (PROUVÉ).** Dérivée logarithmique d'une puissance : `((w−a)^m)'/(w−a)^m = m/(w−a)`
pour `z ≠ a`. Cas `g ≡ 1` de `deriv_div_eq_of_mul_pow`. -/
lemma deriv_div_pow_sub (a : ℂ) (m : ℕ) (z : ℂ) (hz : z ≠ a) :
    deriv (fun w => (w - a) ^ m) z / (z - a) ^ m = (m : ℂ) * (z - a)⁻¹ := by
  rw [deriv_pow_sub a m z]
  field_simp [sub_ne_zero.mpr hz]
  cases m with
  | zero => norm_num
  | succ n =>
      have hn : n + 1 - 1 = n := by omega
      rw [hn, pow_succ]
      ring

/-- **Lemme (PROUVÉ).** Dérivée logarithmique d'un produit de 2 facteurs :
`(f·g)'/(f·g) = f'/f + g'/g` quand `f z ≠ 0` et `g z ≠ 0`. -/
lemma deriv_div_mul (f g : ℂ → ℂ) (z : ℂ) (hfz : f z ≠ 0) (hgz : g z ≠ 0)
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    deriv (f * g) z / (f z * g z) = deriv f z / f z + deriv g z / g z := by
  rw [deriv_mul hf hg]
  field_simp [hfz, hgz]

/-- **Lemme (PROUVÉ).** Dérivée logarithmique d'un produit fini : si les `h i` sont
différentiables en `z` et `h i z ≠ 0` pour tout `i ∈ u`, alors
`(∏ᵢ hᵢ)'/(∏ᵢ hᵢ) = Σᵢ hᵢ'/hᵢ`. -/
lemma deriv_div_finset_prod {ι : Type*} [DecidableEq ι] (h : ι → ℂ → ℂ) (u : Finset ι) (z : ℂ)
    (hd : ∀ i ∈ u, DifferentiableAt ℂ (h i) z) (hz : ∀ i ∈ u, h i z ≠ 0) :
    deriv (∏ i ∈ u, h i) z / (∏ i ∈ u, h i z) = ∑ i ∈ u, deriv (h i) z / h i z := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      have hda : DifferentiableAt ℂ (h a) z := hd a (Finset.mem_insert_self a s)
      have hds : ∀ i ∈ s, DifferentiableAt ℂ (h i) z := fun i hi => hd i (Finset.mem_insert_of_mem hi)
      have hzs : ∀ i ∈ s, h i z ≠ 0 := fun i hi => hz i (Finset.mem_insert_of_mem hi)
      have hprod_ne : (∏ i ∈ s, h i) z ≠ 0 := by
        simpa using (Finset.prod_ne_zero_iff.mpr hzs : ∏ i ∈ s, h i z ≠ 0)
      have ha_ne : h a z ≠ 0 := hz a (Finset.mem_insert_self a s)
      have hdprod : DifferentiableAt ℂ (∏ i ∈ s, h i) z := DifferentiableAt.finsetProd hds
      calc
        deriv (∏ i ∈ insert a s, h i) z / (∏ i ∈ insert a s, h i z)
            = deriv (h a) z / h a z + deriv (∏ i ∈ s, h i) z / (∏ i ∈ s, h i z) := by
              rw [Finset.prod_insert has]
              simpa [Finset.prod_insert has] using
                (deriv_div_mul (h a) (∏ i ∈ s, h i) z ha_ne hprod_ne hda hdprod)
        _ = deriv (h a) z / h a z + ∑ i ∈ s, deriv (h i) z / h i z := by
              rw [ih hds hzs]
        _ = ∑ i ∈ insert a s, deriv (h i) z / h i z := by
              rw [Finset.sum_insert has]

/-- **Théorème (PROUVÉ ⟸ Mathlib).** Localisation d'une fonction holomorphe en un point : si `f`
est analytique en `a` et ne s'annule pas identiquement au voisinage de `a`, alors localement
`f = (z−a)^m · g` avec `g` analytique et `g(a) ≠ 0` (`m` = ordre d'annulation). C'est exactement
`AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff` de Mathlib. -/
theorem exists_localization
    (f : ℂ → ℂ) (a : ℂ)
    (hf : AnalyticAt ℂ f a)
    (hne : ¬ ∀ᶠ z in nhds a, f z = 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ),
      (∀ᶠ z in nhds a, f z = (z - a) ^ m * g z) ∧ AnalyticAt ℂ g a ∧ g a ≠ 0 := by
  rcases (AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff hf).mpr hne with
    ⟨m, g, hg_an, hg_ne, hg_eq⟩
  refine ⟨m, g, ?_, hg_an, hg_ne⟩
  filter_upwards [hg_eq] with z hz
  simpa [smul_eq_mul] using hz

/-- **Théorème (PROUVÉ ⟸ Cauchy).** `∮ (z−a)⁻¹ dz = 2πi` pour `a` dans le disque (`‖a−z₀‖ < r`).
Cas `f ≡ 1` de la formule de Cauchy `circleIntegral_sub_inv_smul_of_differentiable_on_off_countable`. -/
theorem circleIntegral_sub_inv_eq_two_pi_I (a z₀ : ℂ) (r : ℝ) (hr : 0 < r) (ha : ‖a - z₀‖ < r) :
    circleIntegral (fun z => (z - a)⁻¹) z₀ r = (2 * Real.pi * Complex.I : ℂ) := by
  have h := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (R := r) (c := z₀) (w := a)
    (f := fun _ : ℂ => (1 : ℂ)) (s := (∅ : Set ℂ))
    (by simp : (∅ : Set ℂ).Countable)
    (by simpa [Metric.ball, dist_eq_norm] using ha)
    (continuous_const.continuousOn)
    (by intro x hx; exact differentiableAt_const _)
  simpa [smul_eq_mul, mul_one] using h

/-- **Théorème (PROUVÉ ⟸ Cauchy-Goursat).** `∮ g'/g dz = 0` quand la dérivée logarithmique
`g'/g` est holomorphe sur le disque ouvert et continue sur le fermé (hypothèse exacte de
Cauchy-Goursat). Cas `DiffContOnCl.circleIntegral_eq_zero`. -/
theorem circleIntegral_deriv_div_eq_zero
    (g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hdiv : DiffContOnCl ℂ (fun w => deriv g w / g w) (Metric.ball z₀ r)) :
    circleIntegral (fun z => deriv g z / g z) z₀ r = 0 :=
  hdiv.circleIntegral_eq_zero (le_of_lt hr)

/-- **Pont (PROUVÉ).** Si `g` est holomorphe sur un voisinage du disque fermé et sans zéro sur ce
disque fermé, alors la dérivée logarithmique `g'/g` est `DiffContOnCl` (condition d'entrée de
`circleIntegral_deriv_div_eq_zero`). L'holomorphie de `g'` vient de `AnalyticOnNhd.deriv`
(« holomorphe ⟹ dérivée holomorphe »). -/
lemma logDeriv_diffContOnCl_of_analyticOnNhd
    (g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r))
    (hnozero : ∀ z ∈ Metric.closedBall z₀ r, g z ≠ 0) :
    DiffContOnCl ℂ (fun w => deriv g w / g w) (Metric.ball z₀ r) := by
  have hcl : closure (Metric.ball z₀ r) = Metric.closedBall z₀ r := closure_ball z₀ (ne_of_gt hr)
  have hgDiffCont : DiffContOnCl ℂ g (Metric.ball z₀ r) :=
    (hcl ▸ hg.differentiableOn).diffContOnCl
  have hderivDiffCont : DiffContOnCl ℂ (deriv g) (Metric.ball z₀ r) :=
    (hcl ▸ (hg.deriv).differentiableOn).diffContOnCl
  have hginv : DiffContOnCl ℂ g⁻¹ (Metric.ball z₀ r) := by
    refine hgDiffCont.inv ?_
    intro x hx
    exact hnozero x (hcl ▸ hx)
  simpa [div_eq_mul_inv, smul_eq_mul] using hderivDiffCont.smul hginv

/-- **Théorème (PROUVÉ ⟸ Cauchy + Cauchy-Goursat).** Résidu d'un zéro de multiplicité `m` : si
`f = (z−a)^m · g` sur tout `ℂ`, avec `a` à l'intérieur du disque et `g` holomorphe sans zéro sur le
disque fermé, alors `∮ f'/f dz = 2πi · m`. C'est le cœur analytique du théorème des résidus : la
dérivée logarithmique se scinde en `m/(z−a)` (pôle, ⟹ `2πi·m` par Cauchy) et `g'/g` (holomorphe,
⟹ `0` par Cauchy-Goursat). -/
theorem circleIntegral_deriv_div_eq_two_pi_I_mul_of_factorization
    (f g : ℂ → ℂ) (a z₀ : ℂ) (m : ℕ) (r : ℝ) (hr : 0 < r)
    (ha : ‖a - z₀‖ < r)
    (hfact : ∀ z : ℂ, f z = (z - a) ^ m * g z)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r))
    (hgz : ∀ z ∈ Metric.closedBall z₀ r, g z ≠ 0) :
    circleIntegral (fun z => deriv f z / f z) z₀ r = (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by
  have hderiv : deriv f = deriv ((fun w => (w - a) ^ m) * g) := congrArg deriv (funext hfact)
  have hsphere_subset : Metric.sphere z₀ r ⊆ Metric.closedBall z₀ r := by
    intro z hz
    exact Metric.mem_closedBall.mpr (le_of_eq (by simpa [Metric.mem_sphere, dist_eq_norm] using hz))
  -- 1. Décomposition ponctuelle sur le cercle : f'/f = m/(z−a) + g'/g
  have hpt : ∀ z ∈ Metric.sphere z₀ r,
      deriv f z / f z = (m : ℂ) * (z - a)⁻¹ + deriv g z / g z := by
    intro z hz
    have hz_mem_closed : z ∈ Metric.closedBall z₀ r := hsphere_subset hz
    have hz_ne_a : z ≠ a := by
      intro hza
      have hzn : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have : ‖a - z₀‖ = r := by simpa [hza] using hzn
      exact (ne_of_lt ha) this
    have hgz_z : g z ≠ 0 := hgz z hz_mem_closed
    have hg_z : DifferentiableAt ℂ g z := (hg z hz_mem_closed).differentiableAt
    calc
      deriv f z / f z = deriv ((fun w => (w - a) ^ m) * g) z / ((z - a) ^ m * g z) := by
        rw [hderiv, hfact z]
      _ = (m : ℂ) * (z - a)⁻¹ + deriv g z / g z :=
        deriv_div_eq_of_mul_pow a m g z hz_ne_a hgz_z hg_z
  -- 2. Remplacer l'intégrande sur le cercle puis linéariser
  rw [circleIntegral.integral_congr (le_of_lt hr) hpt]
  have hi1 : CircleIntegrable (fun z => (m : ℂ) * (z - a)⁻¹) z₀ r := by
    refine ContinuousOn.circleIntegrable (le_of_lt hr) ?_
    exact continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
      (by
        intro z hz
        have hzn : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hz_ne_a : z ≠ a := by
          intro hza
          have : ‖a - z₀‖ = r := by simpa [hza] using hzn
          exact (ne_of_lt ha) this
        exact sub_ne_zero.mpr hz_ne_a))
  have hdivCont : ContinuousOn (fun w => deriv g w / g w) (Metric.closedBall z₀ r) := by
    have hcl : closure (Metric.ball z₀ r) = Metric.closedBall z₀ r := closure_ball z₀ (ne_of_gt hr)
    simpa [hcl] using (logDeriv_diffContOnCl_of_analyticOnNhd g z₀ r hr hg hgz).continuousOn
  have hi2 : CircleIntegrable (fun z => deriv g z / g z) z₀ r :=
    ContinuousOn.circleIntegrable (le_of_lt hr) (hdivCont.mono hsphere_subset)
  rw [circleIntegral.integral_add hi1 hi2]
  rw [circleIntegral.integral_const_mul]
  rw [circleIntegral_sub_inv_eq_two_pi_I a z₀ r hr ha]
  rw [circleIntegral_deriv_div_eq_zero g z₀ r hr (logDeriv_diffContOnCl_of_analyticOnNhd g z₀ r hr hg hgz)]
  ring

/-- **Théorème (PROUVÉ ⟸ Mathlib).** Finitude des zéros : une fonction holomorphe sur un voisinage
du disque fermé a un diviseur à support fini dans le disque ouvert (donc un nombre fini de zéros).
C'est `MeromorphicOn.divisor_ball_support_finite` (théorie de Nevanlinna). -/
theorem finite_support_divisor_of_analyticOnNhd
    (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r)) :
    (MeromorphicOn.divisor f (Metric.ball z₀ r)).support.Finite :=
  MeromorphicOn.divisor_ball_support_finite hf.meromorphicOn

/-- **Lemme (PROUVÉ ⟸ Mathlib).** Théorème d'identité : si `f` est holomorphe sur un voisinage du
disque fermé et ne s'annule pas sur le bord, alors elle ne s'annule identiquement au voisinage
d'aucun point du disque ouvert. -/
lemma not_identically_zero_on_ball_of_nozero_on_sphere
    (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hnozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0) :
    ∀ z ∈ Metric.ball z₀ r, ¬∀ᶠ w in nhds z, f w = 0 := by
  intro z hz hzero
  have hf_ball : AnalyticOnNhd ℂ f (Metric.ball z₀ r) := hf.mono Metric.ball_subset_closedBall
  have hU : IsPreconnected (Metric.ball z₀ r) := (convex_ball z₀ r).isPreconnected
  have hfz : Set.EqOn f 0 (Metric.ball z₀ r) :=
    hf_ball.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz hzero
  have hcl : closure (Metric.ball z₀ r) = Metric.closedBall z₀ r := closure_ball z₀ (ne_of_gt hr)
  have hcont : ∀ x ∈ closure (Metric.ball z₀ r), ContinuousWithinAt f (Metric.ball z₀ r) x := by
    intro x hx
    exact (hf x (hcl ▸ hx)).continuousAt.continuousWithinAt
  have hfz_closed : Set.EqOn f (fun _ => 0) (Metric.closedBall z₀ r) := by
    simpa [hcl] using
      ContinuousWithinAt.eqOn_const_closure (f := f) (s := Metric.ball z₀ r) (c := 0) hcont hfz
  have hp_sphere : z₀ + (r : ℂ) ∈ Metric.sphere z₀ r := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
    simp [abs_of_pos hr]
  have hp_closed : z₀ + (r : ℂ) ∈ Metric.closedBall z₀ r :=
    Metric.mem_closedBall.mpr (le_of_eq (by simpa [Metric.mem_sphere, dist_eq_norm] using hp_sphere))
  have hf0 : f (z₀ + (r : ℂ)) = 0 := hfz_closed hp_closed
  have hnozero_p : f (z₀ + (r : ℂ)) ≠ 0 := hnozero (z₀ + (r : ℂ)) (by
    simpa [Metric.mem_sphere, dist_eq_norm] using hp_sphere)
  exact hnozero_p hf0

/-- **Théorème (PROUVÉ ⟸ Mathlib).** Factorisation de `f` sur le disque : si `f` est holomorphe
sur le disque ouvert et ne s'annule identiquement au voisinage d'aucun point, alors `f` est
équivalente (modulo un ensemble codiscret = ses zéros) au produit `(∏ᵤ (z−u)^ordre(u)) · g` avec
`g` holomorphe sans zéro. C'est `MeromorphicOn.extract_zeros_poles`. -/
theorem extract_zeros_poles_of_analytic
    (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hnozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball z₀ r) ∧
      (∀ u : Metric.ball z₀ r, g u ≠ 0) ∧
      f =ᶠ[Filter.codiscreteWithin (Metric.ball z₀ r)]
        (∏ᶠ u, (fun z => z - u) ^ (MeromorphicOn.divisor f (Metric.ball z₀ r) u)) • g := by
  have hnotzero : ∀ z ∈ Metric.ball z₀ r, ¬∀ᶠ w in nhds z, f w = 0 :=
    not_identically_zero_on_ball_of_nozero_on_sphere f z₀ r hr hf hnozero
  have h₁ : MeromorphicOn f (Metric.ball z₀ r) := hf.meromorphicOn.mono_set (Metric.ball_subset_closedBall)
  have h₂ : ∀ u : Metric.ball z₀ r, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    have horder : meromorphicOrderAt f u = ENat.map Nat.cast (analyticOrderAt f u) :=
      (hf u (Metric.ball_subset_closedBall u.property)).meromorphicOrderAt_eq
    rw [horder]
    intro htop
    have : analyticOrderAt f u = ⊤ := by
      exact (WithTop.map_eq_top_iff.mp htop)
    exact hnotzero u u.property (analyticOrderAt_eq_top.mp this)
  exact MeromorphicOn.extract_zeros_poles h₁ h₂ (MeromorphicOn.divisor_ball_support_finite hf.meromorphicOn)

/-- **Lemme (PROUVÉ ⟸ Mathlib).** Si `f` et `g` holomorphes coïncident hors d'un ensemble codiscret
du disque fermé, alors `f − g` s'annule au voisinage de tout point de la sphère (théorème
d'identité). -/
lemma eventually_sub_eq_zero_of_eqOn_codiscreteWithin
    (f g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r))
    (hfg : f =ᶠ[Filter.codiscreteWithin (Metric.closedBall z₀ r)] g) :
    ∀ z ∈ Metric.sphere z₀ r, ∀ᶠ w in nhds z, (f - g) w = 0 := by
  intro z hz
  have hz_closed : z ∈ Metric.closedBall z₀ r :=
    Metric.mem_closedBall.mpr (le_of_eq (by simpa [Metric.mem_sphere, dist_eq_norm] using hz))
  have hfg_imp : ∀ᶠ w in nhdsWithin z {z}ᶜ, w ∈ Metric.ball z₀ r → f w = g w := by
    have h := (mem_codiscreteWithin.mp hfg) z hz_closed
    rw [disjoint_principal_right] at h
    filter_upwards [h] with w hw
    intro hwb
    by_contra hfg_ne
    exact hw ⟨Metric.ball_subset_closedBall hwb, hfg_ne⟩
  have hball : ∃ᶠ w in nhdsWithin z {z}ᶜ, w ∈ Metric.ball z₀ r := by
    have hz_cl : z ∈ closure (Metric.ball z₀ r) := by
      have hcl : closure (Metric.ball z₀ r) = Metric.closedBall z₀ r := closure_ball z₀ (ne_of_gt hr)
      simpa [hcl] using hz_closed
    have hz_not_ball : z ∉ Metric.ball z₀ r := by
      intro hwb
      have hlt : dist z z₀ < r := Metric.mem_ball.mp hwb
      have heq : dist z z₀ = r := by simpa only [Metric.mem_sphere] using hz
      exact (ne_of_lt hlt) heq
    have hz_cl' : z ∈ closure (Metric.ball z₀ r \ {z}) := by
      rw [Set.sdiff_singleton_eq_self hz_not_ball]; exact hz_cl
    exact mem_closure_ne_iff_frequently_within.mp hz_cl'
  have hfreq : ∃ᶠ w in nhdsWithin z {z}ᶜ, f w = g w := hball.mp hfg_imp
  have hfreq' : ∃ᶠ w in nhdsWithin z {z}ᶜ, (f - g) w = 0 := by
    simpa [Pi.sub_apply, sub_eq_zero] using hfreq
  exact ((hf z hz_closed).sub (hg z hz_closed)).frequently_zero_iff_eventually_zero.mp hfreq'

/-- **Lemme (PROUVÉ).** Égalité ponctuelle sur la sphère (⟸ `eventually_sub_eq_zero_of_eqOn_codiscreteWithin`). -/
lemma eqOn_sphere_of_eqOn_codiscreteWithin
    (f g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r))
    (hfg : f =ᶠ[Filter.codiscreteWithin (Metric.closedBall z₀ r)] g) :
    Set.EqOn f g (Metric.sphere z₀ r) := by
  intro z hz
  have hzero := eventually_sub_eq_zero_of_eqOn_codiscreteWithin f g z₀ r hr hf hg hfg z hz
  have hfgz : (f - g) z = 0 := by
    simpa [EventuallyEq, eventually_pure] using hzero.filter_mono (pure_le_nhds z)
  exact sub_eq_zero.mp hfgz

/-- **Lemme (PROUVÉ).** Égalité des dérivées sur la sphère (⟸ `eventually_sub_eq_zero_of_eqOn_codiscreteWithin`). -/
lemma deriv_eqOn_sphere_of_eqOn_codiscreteWithin
    (f g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r))
    (hfg : f =ᶠ[Filter.codiscreteWithin (Metric.closedBall z₀ r)] g) :
    Set.EqOn (deriv f) (deriv g) (Metric.sphere z₀ r) := by
  intro z hz
  have hz_closed : z ∈ Metric.closedBall z₀ r :=
    Metric.mem_closedBall.mpr (le_of_eq (by simpa [Metric.mem_sphere, dist_eq_norm] using hz))
  have hzero := eventually_sub_eq_zero_of_eqOn_codiscreteWithin f g z₀ r hr hf hg hfg z hz
  have hde : deriv (f - g) z = 0 := by
    have heq : (f - g) =ᶠ[nhds z] (0 : ℂ → ℂ) := hzero
    have hd : deriv (f - g) z = deriv (0 : ℂ → ℂ) z := by
      simpa [EventuallyEq, eventually_pure] using heq.deriv.filter_mono (pure_le_nhds z)
    simpa [deriv_zero] using hd
  have hderiv_sub : deriv (f - g) z = deriv f z - deriv g z :=
    deriv_sub (hf z hz_closed).differentiableAt (hg z hz_closed).differentiableAt
  rw [hderiv_sub] at hde
  exact sub_eq_zero.mp hde

/-- **Théorème (PROUVÉ ⟸ Mathlib).** Factorisation sur le disque fermé : `f = (∏ᵤ (z−u)^ordre(u)) · g`
(modulo ses zéros, discrets) avec `g` holomorphe sans zéro sur le disque fermé. C'est
`MeromorphicOn.extract_zeros_poles` appliqué à `U = disque fermé` (compact). -/
theorem extract_zeros_poles_on_closedBall
    (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hnozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.closedBall z₀ r) ∧
      (∀ u : Metric.closedBall z₀ r, g u ≠ 0) ∧
      f =ᶠ[Filter.codiscreteWithin (Metric.closedBall z₀ r)]
        (∏ᶠ u, (fun z => z - u) ^ (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u)) • g := by
  have h₂ : ∀ u : Metric.closedBall z₀ r, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    by_cases hu_sphere : ‖(u : ℂ) - z₀‖ = r
    · have hfz : f u ≠ 0 := hnozero u hu_sphere
      have han_order : analyticOrderAt f u = 0 := (hf u u.property).analyticOrderAt_eq_zero.mpr hfz
      have horder : meromorphicOrderAt f u = ENat.map Nat.cast (analyticOrderAt f u) :=
        (hf u u.property).meromorphicOrderAt_eq
      rw [horder, han_order]
      simp
    · have hu_ball : (u : ℂ) ∈ Metric.ball z₀ r := by
        exact Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp u.property)
          (by simpa [dist_eq_norm] using hu_sphere))
      have hnotzero : ¬∀ᶠ w in nhds (u : ℂ), f w = 0 :=
        not_identically_zero_on_ball_of_nozero_on_sphere f z₀ r hr hf hnozero u hu_ball
      have horder : meromorphicOrderAt f u = ENat.map Nat.cast (analyticOrderAt f u) :=
        (hf u u.property).meromorphicOrderAt_eq
      rw [horder]
      intro htop
      have : analyticOrderAt f u = ⊤ := WithTop.map_eq_top_iff.mp htop
      exact hnotzero (analyticOrderAt_eq_top.mp this)
  have h₃ : (MeromorphicOn.divisor f (Metric.closedBall z₀ r)).support.Finite :=
    (MeromorphicOn.divisor f (Metric.closedBall z₀ r)).finiteSupport (isCompact_closedBall z₀ r)
  exact MeromorphicOn.extract_zeros_poles hf.meromorphicOn h₂ h₃

/-- **Lemme (PROUVÉ ⟸ Mathlib).** Pour `f` holomorphe, le diviseur est non négatif, donc la
puissance entière `(w−u)^(diviseur)` coïncide avec la puissance naturelle `(w−u)^(diviseur.toNat)`.
(`AnalyticOnNhd.divisor_nonneg` + `Int.toNat_of_nonneg` + `zpow_natCast`.) -/
lemma pow_divisor_eq
    (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r)) :
    ∀ u ∈ Metric.closedBall z₀ r,
      (fun w : ℂ => (w - u) ^ (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u)) =
      (fun w : ℂ => (w - u) ^ (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u).toNat) := by
  intro u hu
  funext w
  have hnonneg : 0 ≤ MeromorphicOn.divisor f (Metric.closedBall z₀ r) u :=
    (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf) u
  have hDu : MeromorphicOn.divisor f (Metric.closedBall z₀ r) u =
      ((MeromorphicOn.divisor f (Metric.closedBall z₀ r) u).toNat : ℤ) :=
    (Int.toNat_of_nonneg hnonneg).symm
  calc
    (w - u) ^ (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u)
        = (w - u) ^ (((MeromorphicOn.divisor f (Metric.closedBall z₀ r) u).toNat : ℤ)) :=
          congrArg (fun n : ℤ => (w - u) ^ n) hDu
    _ = (w - u) ^ (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u).toNat :=
          zpow_natCast (w - u) (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u).toNat

/-- **Théorème (PROUVÉ ⟸ Mathlib).** Factorisation d'une fonction holomorphe : si `f` est
holomorphe sur un voisinage du disque fermé et sans zéro sur le bord, alors il existe un ensemble
fini de zéros `s` (dans le disque ouvert), des multiplicités `m`, et `g` holomorphe sans zéro tels
que `f = (∏ᵤ (z−u)^mᵤ) · g` sur la sphère, avec `zeroCount = ∑ᵤ mᵤ`. -/
theorem exists_zero_factorization
    (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hnozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0) :
    ∃ (s : Finset ℂ) (m : ℂ → ℕ) (g : ℂ → ℂ),
      (∀ u ∈ s, ‖u - z₀‖ < r) ∧
      (∀ z ∈ Metric.sphere z₀ r, f z = (∏ u ∈ s, (z - u) ^ (m u)) * g z) ∧
      (∀ z ∈ Metric.sphere z₀ r,
        deriv f z = deriv (fun w => (∏ u ∈ s, (w - u) ^ (m u)) * g w) z) ∧
      (AnalyticOnNhd ℂ g (Metric.closedBall z₀ r)) ∧
      (∀ z ∈ Metric.closedBall z₀ r, g z ≠ 0) ∧
      (zeroCount f z₀ r = ∑ u ∈ s, m u) := by
  rcases extract_zeros_poles_on_closedBall f z₀ r hr hf hnozero with ⟨g, hg, hgz, hfg_codisc⟩
  let D := MeromorphicOn.divisor f (Metric.closedBall z₀ r)
  let hsupp : D.support.Finite := D.finiteSupport (isCompact_closedBall z₀ r)
  let s : Finset ℂ := hsupp.toFinset
  let m : ℂ → ℕ := fun u => (D u).toNat
  have h_smul : (∏ u ∈ s, (fun z => z - u) ^ (m u)) • g =
      fun w => (∏ u ∈ s, (w - u) ^ (m u)) * g w := by
    funext w
    simp [Pi.smul_apply, Finset.prod_apply, smul_eq_mul]
  refine ⟨s, m, g, ?ha, ?hfact, ?hderiv, hg, ?hgz, ?hcount⟩
  · -- ha
    intro u hu
    have hu_supp : u ∈ D.support := by
      simpa [s, hsupp.coe_toFinset] using hu
    have hD : D u ≠ 0 := Function.mem_support.mp hu_supp
    have hu_closed : u ∈ Metric.closedBall z₀ r := D.supportWithinDomain hu_supp
    have hfz : f u = 0 := by
      have hDu : D u = (meromorphicOrderAt f u).untop₀ :=
        (hf.meromorphicOn).divisor_apply hu_closed
      have hm0 : meromorphicOrderAt f u ≠ 0 := by
        intro hm
        have : D u = 0 := by rw [hDu, hm]; simp
        exact hD this
      have hm_eq : meromorphicOrderAt f u = ENat.map Nat.cast (analyticOrderAt f u) :=
        (hf u hu_closed).meromorphicOrderAt_eq
      have han : analyticOrderAt f u ≠ 0 := by
        intro han0
        have : ENat.map Nat.cast (analyticOrderAt f u) = (0 : WithTop ℤ) := by rw [han0]; rfl
        have : meromorphicOrderAt f u = 0 := by rw [hm_eq, this]
        exact hm0 this
      exact apply_eq_zero_of_analyticOrderAt_ne_zero han
    have hlt : ‖u - z₀‖ < r := by
      by_contra hnot
      have hle : ‖u - z₀‖ ≤ r := by simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hu_closed)
      have heq : ‖u - z₀‖ = r := le_antisymm hle (le_of_not_gt hnot)
      exact hnozero u heq hfz
    exact hlt
  · -- hfact
    intro z hz
    let h : ℂ → ℂ := fun w => (∏ u ∈ s, (w - u) ^ (m u)) * g w
    have hprod_finsum : (∏ᶠ u, (fun w => w - u) ^ (D u)) = (∏ u ∈ s, (fun w => w - u) ^ (D u)) := by
      refine finprod_eq_prod_of_mulSupport_subset (fun u : ℂ => (fun w : ℂ => w - u) ^ (D u)) ?_
      intro u hu
      have hD : D u ≠ 0 := by
        intro hD0
        have : (fun w : ℂ => w - u) ^ (D u) = 1 := by rw [hD0, zpow_zero]
        exact hu this
      simpa [s, hsupp.coe_toFinset] using (Function.mem_support.mpr hD)
    have hprod_pow : (∏ u ∈ s, (fun w => w - u) ^ (D u)) = (∏ u ∈ s, (fun w => w - u) ^ (m u)) := by
      refine Finset.prod_congr rfl ?_
      intro u hu
      have hu_closed : u ∈ Metric.closedBall z₀ r := D.supportWithinDomain (by simpa [s] using hu)
      exact (pow_divisor_eq f z₀ r hf u hu_closed)
    have hfg' : f =ᶠ[Filter.codiscreteWithin (Metric.closedBall z₀ r)] h := by
      have h1 : f =ᶠ[Filter.codiscreteWithin (Metric.closedBall z₀ r)]
          (∏ u ∈ s, (fun z => z - u) ^ (D u)) • g := by
        rw [hprod_finsum] at hfg_codisc
        exact hfg_codisc
      have h2 : f =ᶠ[Filter.codiscreteWithin (Metric.closedBall z₀ r)]
          (∏ u ∈ s, (fun z => z - u) ^ (m u)) • g := by
        rw [hprod_pow] at h1
        exact h1
      simpa only [h, h_smul] using h2
    have h_an : AnalyticOnNhd ℂ h (Metric.closedBall z₀ r) := by fun_prop
    have hfgz' := eqOn_sphere_of_eqOn_codiscreteWithin f h z₀ r hr hf h_an hfg'
    simpa [h] using hfgz' hz
  · -- hderiv
    intro z hz
    let h : ℂ → ℂ := fun w => (∏ u ∈ s, (w - u) ^ (m u)) * g w
    have hprod_finsum : (∏ᶠ u, (fun w => w - u) ^ (D u)) = (∏ u ∈ s, (fun w => w - u) ^ (D u)) := by
      refine finprod_eq_prod_of_mulSupport_subset (fun u : ℂ => (fun w : ℂ => w - u) ^ (D u)) ?_
      intro u hu
      have hD : D u ≠ 0 := by
        intro hD0
        have : (fun w : ℂ => w - u) ^ (D u) = 1 := by rw [hD0, zpow_zero]
        exact hu this
      simpa [s, hsupp.coe_toFinset] using (Function.mem_support.mpr hD)
    have hprod_pow : (∏ u ∈ s, (fun w => w - u) ^ (D u)) = (∏ u ∈ s, (fun w => w - u) ^ (m u)) := by
      refine Finset.prod_congr rfl ?_
      intro u hu
      have hu_closed : u ∈ Metric.closedBall z₀ r := D.supportWithinDomain (by simpa [s] using hu)
      exact (pow_divisor_eq f z₀ r hf u hu_closed)
    have hfg' : f =ᶠ[Filter.codiscreteWithin (Metric.closedBall z₀ r)] h := by
      have h1 : f =ᶠ[Filter.codiscreteWithin (Metric.closedBall z₀ r)]
          (∏ u ∈ s, (fun z => z - u) ^ (D u)) • g := by
        rw [hprod_finsum] at hfg_codisc
        exact hfg_codisc
      have h2 : f =ᶠ[Filter.codiscreteWithin (Metric.closedBall z₀ r)]
          (∏ u ∈ s, (fun z => z - u) ^ (m u)) • g := by
        rw [hprod_pow] at h1
        exact h1
      simpa only [h, h_smul] using h2
    have h_an : AnalyticOnNhd ℂ h (Metric.closedBall z₀ r) := by fun_prop
    have hderiv' := deriv_eqOn_sphere_of_eqOn_codiscreteWithin f h z₀ r hr hf h_an hfg'
    simpa [h] using hderiv' hz
  · -- hgz
    intro z hz
    exact hgz ⟨z, hz⟩
  · -- hcount
    have hsup : Function.support (fun u => (D u).toNat) ⊆ ↑s := by
      intro u hu
      have hD : D u ≠ 0 := by
        intro hD0
        have : (D u).toNat = 0 := by rw [hD0]; rfl
        exact hu this
      simpa [s, hsupp.coe_toFinset] using (Function.mem_support.mpr hD)
    have hsum : (∑ᶠ u, (D u).toNat) = ∑ u ∈ s, (D u).toNat :=
      finsum_eq_sum_of_support_subset (fun u => (D u).toNat) hsup
    simpa [zeroCount, D, m] using hsum

/-- **Théorème (PROUVÉ ⟸ Cauchy + localisation + sommation).** L'intégrale de `f'/f` sur le cercle
vaut `2πi` fois le nombre de zéros (avec multiplicité) : chaque zéro `aᵢ` de multiplicité `mᵢ`
contribue `∮ mᵢ/(z−aᵢ) = 2πi·mᵢ` (Cauchy), et le reste `∮ g'/g = 0` (Cauchy-Goursat, car `g` sans
zéro). -/
theorem circleIntegral_deriv_div_eq_two_pi_I_mul_zeroCount
    (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hnozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0) :
    circleIntegral (fun z => deriv f z / f z) z₀ r =
      (2 * Real.pi * Complex.I : ℂ) * (zeroCount f z₀ r : ℂ) := by
  rcases exists_zero_factorization f z₀ r hr hf hnozero with
    ⟨s, m, g, ha, hfact, hderiv, hg, hgz, hcount⟩
  let hfun : ℂ → ℂ → ℂ := fun u w => (w - u) ^ (m u)
  -- 1. Décomposition ponctuelle sur le cercle : f'/f = Σᵤ mᵤ/(z−u) + g'/g
  have hpt : ∀ z ∈ Metric.sphere z₀ r,
      deriv f z / f z = (∑ u ∈ s, (m u : ℂ) * (z - u)⁻¹) + deriv g z / g z := by
    intro z hz
    have hz_mem_closed : z ∈ Metric.closedBall z₀ r :=
      Metric.mem_closedBall.mpr (le_of_eq (by simpa [Metric.mem_sphere, dist_eq_norm] using hz))
    have hz_ne_u : ∀ u ∈ s, z ≠ u := by
      intro u hu hzu
      have hzn : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have : ‖u - z₀‖ = r := by simpa [hzu] using hzn
      exact (ne_of_lt (ha u hu)) this
    have hg_z : DifferentiableAt ℂ g z := (hg z hz_mem_closed).differentiableAt
    have hgz_z : g z ≠ 0 := hgz z hz_mem_closed
    have hd_hfun : ∀ u ∈ s, DifferentiableAt ℂ (hfun u) z := fun u _ => by fun_prop
    have hz_hfun : ∀ u ∈ s, hfun u z ≠ 0 := fun u hu =>
      pow_ne_zero (m u) (sub_ne_zero.mpr (hz_ne_u u hu))
    have hd_P : DifferentiableAt ℂ (∏ u ∈ s, hfun u) z := DifferentiableAt.finsetProd hd_hfun
    have hP_ne : (∏ u ∈ s, hfun u) z ≠ 0 := by
      simpa [Finset.prod_apply] using (Finset.prod_ne_zero_iff.mpr hz_hfun : ∏ u ∈ s, hfun u z ≠ 0)
    calc
      deriv f z / f z
          = deriv ((∏ u ∈ s, hfun u) * g) z / ((∏ u ∈ s, hfun u z) * g z) := by
            rw [hderiv z hz, hfact z hz]
            congr 1
            · exact congrArg (fun h => deriv h z) (by
                ext w
                simp [hfun, Finset.prod_apply])
      _ = deriv (∏ u ∈ s, hfun u) z / (∏ u ∈ s, hfun u z) + deriv g z / g z := by
          simpa [Finset.prod_apply] using
            deriv_div_mul (∏ u ∈ s, hfun u) g z hP_ne hgz_z hd_P hg_z
      _ = (∑ u ∈ s, deriv (hfun u) z / hfun u z) + deriv g z / g z := by
          rw [deriv_div_finset_prod hfun s z hd_hfun hz_hfun]
      _ = (∑ u ∈ s, (m u : ℂ) * (z - u)⁻¹) + deriv g z / g z := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro u hu
          exact deriv_div_pow_sub u (m u) z (hz_ne_u u hu)
  -- 2. Remplacer l'intégrande puis linéariser
  rw [circleIntegral.integral_congr (le_of_lt hr) hpt]
  have hcont_term : ∀ u ∈ s, ContinuousOn (fun z => (m u : ℂ) * (z - u)⁻¹) (Metric.sphere z₀ r) := by
    intro u hu
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
    intro z hz
    have hzn : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hz_ne : z ≠ u := by
      intro hzu
      have : ‖u - z₀‖ = r := by simpa [hzu] using hzn
      exact (ne_of_lt (ha u hu)) this
    exact sub_ne_zero.mpr hz_ne
  have hi_sum : CircleIntegrable (fun z => ∑ u ∈ s, (m u : ℂ) * (z - u)⁻¹) z₀ r := by
    refine ContinuousOn.circleIntegrable (le_of_lt hr) ?_
    exact continuousOn_finsetSum s (fun u hu => hcont_term u hu)
  have hi_g : CircleIntegrable (fun z => deriv g z / g z) z₀ r := by
    have hdivCont : ContinuousOn (fun w => deriv g w / g w) (Metric.closedBall z₀ r) := by
      have hcl : closure (Metric.ball z₀ r) = Metric.closedBall z₀ r := closure_ball z₀ (ne_of_gt hr)
      simpa [hcl] using (logDeriv_diffContOnCl_of_analyticOnNhd g z₀ r hr hg hgz).continuousOn
    exact ContinuousOn.circleIntegrable (le_of_lt hr) (hdivCont.mono (by
      intro z hz
      exact Metric.mem_closedBall.mpr (le_of_eq (by simpa [Metric.mem_sphere, dist_eq_norm] using hz))))
  rw [circleIntegral.integral_add hi_sum hi_g]
  rw [circleIntegral.integral_fun_sum (s := s) (f := fun u z => (m u : ℂ) * (z - u)⁻¹)
    (fun u hu => ContinuousOn.circleIntegrable (le_of_lt hr) (hcont_term u hu))]
  rw [Finset.sum_congr rfl (fun u hu => by
        rw [circleIntegral.integral_const_mul, circleIntegral_sub_inv_eq_two_pi_I u z₀ r hr (ha u hu)])]
  rw [circleIntegral_deriv_div_eq_zero g z₀ r hr (logDeriv_diffContOnCl_of_analyticOnNhd g z₀ r hr hg hgz)]
  rw [add_zero, ← Finset.sum_mul, ← Nat.cast_sum, ← hcount]
  ring

/-- **Théorème (PROUVÉ ⟸ résidu).** Le nombre d'enroulement complexe vaut le nombre de zéros :
`windingNumberComplex = (zeroCount : ℂ)`. -/
theorem windingNumberComplex_eq_zeroCount
    (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hnozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0) :
    windingNumberComplex f z₀ r = (zeroCount f z₀ r : ℂ) := by
  unfold windingNumberComplex
  rw [circleIntegral_deriv_div_eq_two_pi_I_mul_zeroCount f z₀ r hr hf hnozero]
  rw [← mul_assoc]
  rw [inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero)]
  simp

/-- **Théorème (PROUVÉ ⟸ résidu).** Le nombre d'enroulement complexe coïncide avec l'entier
`windingNumber` (par le principe de l'argument : l'intégrale `(1/2πi) ∮ f'/f` vaut le nombre de
zéros). -/
theorem windingNumberComplex_eq_int (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hnozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0) :
    windingNumberComplex f z₀ r = (windingNumber f z₀ r : ℂ) := by
  simpa [windingNumber] using windingNumberComplex_eq_zeroCount f z₀ r hr hf hnozero

/-- **Théorème (PROUVÉ ⟸ forme intégrale).** Le nombre d'enroulement entier vaut le nombre de
zéros : `(zeroCount : ℤ) = windingNumber`. -/
theorem argument_principle_winding
    (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hnozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0) :
    (zeroCount f z₀ r : ℤ) = windingNumber f z₀ r := by
  have h1 : windingNumberComplex f z₀ r = (zeroCount f z₀ r : ℂ) :=
    windingNumberComplex_eq_zeroCount f z₀ r hr hf hnozero
  have h2 : windingNumberComplex f z₀ r = (windingNumber f z₀ r : ℂ) :=
    windingNumberComplex_eq_int f z₀ r hr hf hnozero
  have hmain : (zeroCount f z₀ r : ℂ) = (windingNumber f z₀ r : ℂ) := h1.symm.trans h2
  exact_mod_cast hmain

/-- **Lemme (PROUVÉ).** Une fonction continue à valeurs dans `ℕ` (discret) est constante sur
`[0,1]` (connexe). -/
lemma eq_of_continuousOn_nat_Icc {N : ℝ → ℕ} (hcont : Continuous N) {t u : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) : N t = N u := by
  have hLC : IsLocallyConstant N := (IsLocallyConstant.iff_continuous N).mpr hcont
  exact hLC.apply_eq_of_isPreconnected isPreconnected_Icc ht hu

/-- **Lemme (PROUVÉ).** Deux entiers dont la distance complexe est `< 1` sont égaux. -/
lemma eq_of_norm_sub_lt_one_nat (n m : ℕ) (h : ‖(n : ℂ) - (m : ℂ)‖ < 1) : n = m := by
  have hz : |((n : ℤ) - (m : ℤ) : ℝ)| < 1 := by
    have h' : ‖(n : ℂ) - (m : ℂ)‖ = |((n : ℤ) - (m : ℤ) : ℝ)| := by
      rw [Complex.norm_def]
      have hcast : (n : ℂ) - (m : ℂ) = ↑((n : ℤ) - (m : ℤ)) := by norm_num
      rw [hcast]
      rw [Complex.normSq_intCast]
      rw [← sq, Real.sqrt_sq_eq_abs]
      norm_num
    simpa [h'] using h
  have hz' : |(n : ℤ) - (m : ℤ)| < 1 := by exact_mod_cast hz
  exact_mod_cast (sub_eq_zero.mp (Int.abs_lt_one_iff.mp hz'))

/-- **Lemme (PROUVÉ).** La dérivée d'une combinaison linéaire `w ↦ c₁·f w + c₂·g w` :
`deriv (fun w => c₁ * f w + c₂ * g w) z = c₁ * deriv f z + c₂ * deriv g z`. -/
lemma deriv_linear_combination (f g : ℂ → ℂ) (c₁ c₂ : ℂ) (z : ℂ)
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    deriv (fun w => c₁ * f w + c₂ * g w) z = c₁ * deriv f z + c₂ * deriv g z := by
  have hfc : DifferentiableAt ℂ (fun w => c₁ * f w) z := hf.const_mul c₁
  have hgc : DifferentiableAt ℂ (fun w => c₂ * g w) z := hg.const_mul c₂
  change deriv ((fun w => c₁ * f w) + (fun w => c₂ * g w)) z = c₁ * deriv f z + c₂ * deriv g z
  rw [deriv_add hfc hgc]
  rw [deriv_const_mul c₁ hf, deriv_const_mul c₂ hg]

/-- **Théorème (PROUVÉ ⟸ déformation linéaire).** Rouché : si `|g−f| < |f|` sur le cercle, le
segment `(1−t)f + t g` ne s'annule pas, donc le comptage `zeroCount` est constant en `t` (continu +
entier sur `[0,1]` connexe). -/
theorem windingNumber_homotopy
    (f g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r))
    (h_lt : ∀ z : ℂ, ‖z - z₀‖ = r → ‖g z - f z‖ < ‖f z‖) :
    windingNumber f z₀ r = windingNumber g z₀ r := by
  unfold windingNumber
  congr 1
  let fₜ : ℝ → ℂ → ℂ := fun t z => ((1 - t : ℝ) : ℂ) * f z + (t : ℂ) * g z
  have hfₜ_an : ∀ t, AnalyticOnNhd ℂ (fₜ t) (Metric.closedBall z₀ r) := by
    intro t
    fun_prop
  have hfₜ_ne : ∀ t ∈ Set.Icc 0 1, ∀ z ∈ Metric.sphere z₀ r, fₜ t z ≠ 0 := by
    intro t ht z hz
    have hnorm : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hlt := h_lt z hnorm
    have hgfe : ‖g z - f z‖ < ‖f z‖ := by simpa [dist_eq_norm, norm_sub_rev] using hlt
    have hpos : 0 < ‖fₜ t z‖ := by
      have hsub : f z = fₜ t z - t • (g z - f z) := by
        simp [fₜ, sub_eq_iff_eq_add]
        ring
      have h1 : ‖f z‖ ≤ ‖fₜ t z‖ + t * ‖g z - f z‖ := by
        calc
          ‖f z‖ = ‖fₜ t z - t • (g z - f z)‖ := congrArg norm hsub
          _ ≤ ‖fₜ t z‖ + ‖t • (g z - f z)‖ := norm_sub_le _ _
          _ = ‖fₜ t z‖ + t * ‖g z - f z‖ := by simp [norm_smul, abs_of_nonneg ht.1]
      have h2 : t * ‖g z - f z‖ ≤ ‖g z - f z‖ :=
        mul_le_of_le_one_left (norm_nonneg _) ht.2
      nlinarith
    exact norm_pos_iff.mp hpos
  -- continuité de t ↦ ∮ (fₜ t)'/(fₜ t) sur [0,1] (uniforme sur le compact [0,1]×cercle)
  have hcont : ContinuousOn
      (fun t => circleIntegral (fun z => deriv (fₜ t) z / fₜ t z) z₀ r) (Set.Icc 0 1) := by
    intro t ht
    -- (i) joint continuity of (t, z) ↦ deriv (fₜ t) z / fₜ t z on Icc 0 1 ×ˢ sphere z₀ r
    have hG_cont : ContinuousOn (fun p : ℝ × ℂ => deriv (fₜ p.1) p.2 / fₜ p.1 p.2)
        ((Set.Icc 0 1) ×ˢ (Metric.sphere z₀ r)) := by
      have hdfc : ContinuousOn (deriv f) (Metric.sphere z₀ r) :=
        hf.deriv.continuousOn.mono (fun z hz => Metric.sphere_subset_closedBall hz)
      have hdgc : ContinuousOn (deriv g) (Metric.sphere z₀ r) :=
        hg.deriv.continuousOn.mono (fun z hz => Metric.sphere_subset_closedBall hz)
      have hsnd : ContinuousOn (fun p : ℝ × ℂ => p.2) ((Set.Icc 0 1) ×ˢ (Metric.sphere z₀ r)) := by fun_prop
      have hcoef1 : ContinuousOn (fun p : ℝ × ℂ => ((1 - p.1 : ℝ) : ℂ))
          ((Set.Icc 0 1) ×ˢ (Metric.sphere z₀ r)) := by fun_prop
      have hcoef2 : ContinuousOn (fun p : ℝ × ℂ => (p.1 : ℂ))
          ((Set.Icc 0 1) ×ˢ (Metric.sphere z₀ r)) := by fun_prop
      have hnum_cont : ContinuousOn (fun p : ℝ × ℂ => deriv (fₜ p.1) p.2)
          ((Set.Icc 0 1) ×ˢ (Metric.sphere z₀ r)) := by
        have hrhs : ContinuousOn (fun p : ℝ × ℂ =>
            ((1 - p.1 : ℝ) : ℂ) * deriv f p.2 + (p.1 : ℂ) * deriv g p.2)
            ((Set.Icc 0 1) ×ˢ (Metric.sphere z₀ r)) := by
          exact (hcoef1.mul (hdfc.comp hsnd (by intro p hp; exact hp.2))).add
            (hcoef2.mul (hdgc.comp hsnd (by intro p hp; exact hp.2)))
        refine hrhs.congr ?heq
        intro p hp
        have hfd : DifferentiableAt ℂ f p.2 := (hf p.2 (Metric.sphere_subset_closedBall hp.2)).differentiableAt
        have hgd : DifferentiableAt ℂ g p.2 := (hg p.2 (Metric.sphere_subset_closedBall hp.2)).differentiableAt
        have hderiv := deriv_linear_combination f g ((1 - p.1 : ℝ) : ℂ) (p.1 : ℂ) p.2 hfd hgd
        dsimp [fₜ]
        exact hderiv
      have hden_cont : ContinuousOn (fun p : ℝ × ℂ => fₜ p.1 p.2)
          ((Set.Icc 0 1) ×ˢ (Metric.sphere z₀ r)) := by
        have hfc : ContinuousOn f (Metric.sphere z₀ r) :=
          hf.continuousOn.mono (fun z hz => Metric.sphere_subset_closedBall hz)
        have hgc : ContinuousOn g (Metric.sphere z₀ r) :=
          hg.continuousOn.mono (fun z hz => Metric.sphere_subset_closedBall hz)
        have hrhs : ContinuousOn (fun p : ℝ × ℂ =>
            ((1 - p.1 : ℝ) : ℂ) * f p.2 + (p.1 : ℂ) * g p.2)
            ((Set.Icc 0 1) ×ˢ (Metric.sphere z₀ r)) := by
          exact (hcoef1.mul (hfc.comp hsnd (by intro p hp; exact hp.2))).add
            (hcoef2.mul (hgc.comp hsnd (by intro p hp; exact hp.2)))
        dsimp [fₜ]
        exact hrhs
      refine ContinuousOn.div hnum_cont hden_cont ?_
      intro p hp
      exact hfₜ_ne p.1 hp.1 p.2 hp.2
    -- (ii) uniform convergence on the sphere (via Heine–Cantor)
    have hTendUnif : TendstoUniformlyOn (fun s z => deriv (fₜ s) z / fₜ s z)
        (fun z => deriv (fₜ t) z / fₜ t z) (nhdsWithin t (Set.Icc 0 1)) (Metric.sphere z₀ r) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let u : Set (ℂ × ℂ) := {q | dist q.1 q.2 < ε}
      have hu : u ∈ 𝓤 ℂ := Metric.dist_mem_uniformity hε
      rcases (isCompact_sphere z₀ r).mem_uniformity_of_prod (f := fun s z => deriv (fₜ s) z / fₜ s z)
        hG_cont ht hu with ⟨v, hv, hvv⟩
      exact mem_of_superset hv (by intro p hp x hx; simpa [u, dist_comm] using (hvv p hp x hx))
    -- (iii) continuity of the circle integral via the circle-integral convergence lemma
    have hfs_cont : ∀ᶠ s in nhdsWithin t (Set.Icc 0 1),
        ContinuousOn (fun z => deriv (fₜ s) z / fₜ s z) (Metric.sphere z₀ r) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hfs_an : AnalyticOnNhd ℂ (fₜ s) (Metric.closedBall z₀ r) := hfₜ_an s
      refine ContinuousOn.div ?_ ?_ ?_
      · exact hfs_an.deriv.continuousOn.mono (fun z hz => Metric.sphere_subset_closedBall hz)
      · exact hfs_an.continuousOn.mono (fun z hz => Metric.sphere_subset_closedBall hz)
      · intro z hz
        exact hfₜ_ne s hs z hz
    exact (TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn (c := z₀) (R := r)
      (l := nhdsWithin t (Set.Icc 0 1)) (f := fun s z => deriv (fₜ s) z / fₜ s z)
      (g := fun z => deriv (fₜ t) z / fₜ t z) hr.le hfs_cont hTendUnif)
  -- comptage = (2πi)⁻¹ * ∮ (fₜ t)'/(fₜ t), donc continu
  have hN : ContinuousOn (fun t => (zeroCount (fₜ t) z₀ r : ℂ)) (Set.Icc 0 1) := by
    have hres : ∀ s ∈ Set.Icc 0 1,
        (zeroCount (fₜ s) z₀ r : ℂ) =
          ((2 * Real.pi * Complex.I : ℂ)⁻¹) * circleIntegral (fun z => deriv (fₜ s) z / fₜ s z) z₀ r := by
      intro s hs
      have h2πi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        norm_num [Complex.I_ne_zero, Real.pi_ne_zero]
      have hres' := circleIntegral_deriv_div_eq_two_pi_I_mul_zeroCount (fₜ s) z₀ r hr (hfₜ_an s)
        (by intro z hz; exact hfₜ_ne s hs z (by simpa [Metric.mem_sphere, dist_eq_norm] using hz))
      rw [hres', ← mul_assoc, inv_mul_cancel₀ h2πi_ne, one_mul]
    have h1 : ContinuousOn (fun t => ((2 * Real.pi * Complex.I : ℂ)⁻¹) *
        circleIntegral (fun z => deriv (fₜ t) z / fₜ t z) z₀ r) (Set.Icc 0 1) := hcont.const_mul _
    refine h1.congr ?_
    intro s hs
    exact hres s hs
  -- constante sur [0,1] connexe (via IsPreconnected.constant_of_mapsTo vers les entiers, discrets)
  have hconst : ∀ t u, t ∈ Set.Icc 0 1 → u ∈ Set.Icc 0 1 →
      zeroCount (fₜ t) z₀ r = zeroCount (fₜ u) z₀ r := by
    intro t u ht hu
    have hT : IsDiscrete (Set.range (fun n : ℕ => (n : ℂ))) := by
      rw [isDiscrete_iff_forall_mem_exists_isOpen]
      intro y hy
      rcases hy with ⟨n, rfl⟩
      refine ⟨Metric.ball (n : ℂ) (1 / 2), Metric.isOpen_ball, ?_⟩
      ext x
      constructor
      · intro hx
        rcases hx.2 with ⟨m, rfl⟩
        have hlt : ‖(m : ℂ) - (n : ℂ)‖ < 1 / 2 := by
          simpa [dist_eq_norm] using (Metric.mem_ball.mp hx.1)
        have : m = n := eq_of_norm_sub_lt_one_nat m n (by linarith)
        rw [this]
        simp
      · intro hx
        rw [hx]
        refine ⟨by simp, ⟨n, rfl⟩⟩
    have hTm : Set.MapsTo (fun t => (zeroCount (fₜ t) z₀ r : ℂ)) (Set.Icc 0 1)
        (Set.range (fun n : ℕ => (n : ℂ))) := by
      intro t ht
      exact ⟨zeroCount (fₜ t) z₀ r, rfl⟩
    have hEq := (isPreconnected_Icc (a := (0 : ℝ)) (b := (1 : ℝ)) : IsPreconnected (Set.Icc (0 : ℝ) (1 : ℝ))).constant_of_mapsTo hT hN hTm ht hu
    exact_mod_cast hEq
  have h0 : zeroCount (fₜ 0) z₀ r = zeroCount f z₀ r := by simp [fₜ]
  have h1 : zeroCount (fₜ 1) z₀ r = zeroCount g z₀ r := by simp [fₜ]
  rw [← h0, ← h1]
  exact hconst 0 1 (by simp) (by simp)

/-- **Théorème (PROUVÉ).** Le principe de l'argument, forme « stabilité », découle du nombre
d'enroulement : `#zéros(f) = n(f) = n(g) = #zéros(g)`. -/
theorem argument_principle_stability
    (f g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r))
    (h_lt : ∀ z : ℂ, ‖z - z₀‖ = r → ‖g z - f z‖ < ‖f z‖) :
    zeroCount f z₀ r = zeroCount g z₀ r := by
  have hf_nozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0 := by
    intro z hz hfz
    have hlt := h_lt z hz
    rw [hfz] at hlt
    have : ‖g z‖ < 0 := by simpa using hlt
    exact (not_lt_of_ge (norm_nonneg _)) this
  have hg_nozero : ∀ z : ℂ, ‖z - z₀‖ = r → g z ≠ 0 := by
    intro z hz hgz
    have hlt := h_lt z hz
    rw [hgz] at hlt
    have : ‖f z‖ < ‖f z‖ := by simpa using hlt
    exact (lt_irrefl _) this
  have h1 : (zeroCount f z₀ r : ℤ) = windingNumber f z₀ r :=
    argument_principle_winding f z₀ r hr hf hf_nozero
  have h2 : windingNumber f z₀ r = windingNumber g z₀ r :=
    windingNumber_homotopy f g z₀ r hr hf hg h_lt
  have h3 : windingNumber g z₀ r = (zeroCount g z₀ r : ℤ) :=
    (argument_principle_winding g z₀ r hr hg hg_nozero).symm
  have hmain : (zeroCount f z₀ r : ℤ) = (zeroCount g z₀ r : ℤ) := h1.trans (h2.trans h3)
  exact Int.ofNat.inj hmain

/-- **Lemme (PROUVÉ ⟸ Mathlib).** Diviseur non nul ⟹ zéro. -/
lemma apply_eq_zero_of_divisor_ne_zero
    (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r)) :
    ∀ u ∈ Metric.closedBall z₀ r,
      MeromorphicOn.divisor f (Metric.closedBall z₀ r) u ≠ 0 → f u = 0 := by
  intro u hu hD
  have hDu : MeromorphicOn.divisor f (Metric.closedBall z₀ r) u = (meromorphicOrderAt f u).untop₀ :=
    (hf.meromorphicOn).divisor_apply hu
  have hm0 : meromorphicOrderAt f u ≠ 0 := by
    intro hm
    have : MeromorphicOn.divisor f (Metric.closedBall z₀ r) u = 0 := by rw [hDu, hm]; simp
    exact hD this
  have hm_eq : meromorphicOrderAt f u = ENat.map Nat.cast (analyticOrderAt f u) :=
    (hf u hu).meromorphicOrderAt_eq
  have han : analyticOrderAt f u ≠ 0 := by
    intro han0
    have : ENat.map Nat.cast (analyticOrderAt f u) = (0 : WithTop ℤ) := by rw [han0]; rfl
    have : meromorphicOrderAt f u = 0 := by rw [hm_eq, this]
    exact hm0 this
  exact apply_eq_zero_of_analyticOrderAt_ne_zero han

/-- **Théorème (PROUVÉ ⟸ Mathlib).** `f` a un zéro dans le disque ouvert ssi `zeroCount f z₀ r ≥ 1`. -/
theorem zeroCount_pos_iff_has_zero (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hnozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0) :
    1 ≤ zeroCount f z₀ r ↔ ∃ z : ℂ, ‖z - z₀‖ < r ∧ f z = 0 := by
  constructor
  · intro h
    have hex : ∃ u, MeromorphicOn.divisor f (Metric.closedBall z₀ r) u ≠ 0 := by
      by_contra hnot
      push_neg at hnot
      have hz : zeroCount f z₀ r = 0 := by
        simp [zeroCount]
        exact finsum_eq_zero_of_forall_eq_zero (fun u => by simp [hnot u])
      omega
    rcases hex with ⟨u, hD⟩
    have hu_supp : u ∈ (MeromorphicOn.divisor f (Metric.closedBall z₀ r)).support :=
      Function.mem_support.mpr hD
    have hu_closed : u ∈ Metric.closedBall z₀ r :=
      (MeromorphicOn.divisor f (Metric.closedBall z₀ r)).supportWithinDomain hu_supp
    have hfz : f u = 0 := apply_eq_zero_of_divisor_ne_zero f z₀ r hf u hu_closed hD
    have hlt : ‖u - z₀‖ < r := by
      by_contra hnot
      have hle : ‖u - z₀‖ ≤ r := by
        simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hu_closed)
      have heq : ‖u - z₀‖ = r := le_antisymm hle (le_of_not_gt hnot)
      exact hnozero u heq hfz
    exact ⟨u, hlt, hfz⟩
  · rintro ⟨z, hz, hfz⟩
    have hz_closed : z ∈ Metric.closedBall z₀ r := Metric.ball_subset_closedBall (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have han : analyticOrderAt f z ≠ 0 := by
      intro han0
      have hfz_ne : f z ≠ 0 := (hf z hz_closed).analyticOrderAt_eq_zero.mp han0
      exact hfz_ne hfz
    have hDz : 1 ≤ (MeromorphicOn.divisor f (Metric.closedBall z₀ r) z).toNat := by
      have hz_ball : z ∈ Metric.ball z₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have han_ne_top : analyticOrderAt f z ≠ ⊤ := by
        intro htop
        exact (not_identically_zero_on_ball_of_nozero_on_sphere f z₀ r hr hf hnozero z hz_ball)
          (analyticOrderAt_eq_top.mp htop)
      have hD_eq : MeromorphicOn.divisor f (Metric.closedBall z₀ r) z =
          (meromorphicOrderAt f z).untop₀ := (hf.meromorphicOn).divisor_apply hz_closed
      have hm_eq : meromorphicOrderAt f z = ENat.map Nat.cast (analyticOrderAt f z) :=
        (hf z hz_closed).meromorphicOrderAt_eq
      rw [hD_eq, hm_eq]
      rcases (WithTop.ne_top_iff_exists.mp han_ne_top) with ⟨n, hn⟩
      have hn0 : n ≠ 0 := by
        intro h0
        have : analyticOrderAt f z = 0 := by rw [← hn, h0]; rfl
        exact han this
      have hn1 : 1 ≤ n := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hn0)
      rw [← hn]
      simpa [hn1]
    have hcount : 1 ≤ zeroCount f z₀ r := by
      have hDz_ne : MeromorphicOn.divisor f (Metric.closedBall z₀ r) z ≠ 0 := by
        intro hD0
        have : (MeromorphicOn.divisor f (Metric.closedBall z₀ r) z).toNat = 0 := by rw [hD0]; rfl
        exact (Nat.not_succ_le_zero 0) (by simpa [this] using hDz)
      have hz_supp : z ∈ (MeromorphicOn.divisor f (Metric.closedBall z₀ r)).support :=
        Function.mem_support.mpr hDz_ne
      let hsupp := (MeromorphicOn.divisor f (Metric.closedBall z₀ r)).finiteSupport (isCompact_closedBall z₀ r)
      let s : Finset ℂ := hsupp.toFinset
      have hsum : zeroCount f z₀ r = ∑ u ∈ s, (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u).toNat := by
        simpa [zeroCount] using finsum_eq_sum_of_support_subset
          (fun u => (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u).toNat) (by
            intro u hu
            have hD : MeromorphicOn.divisor f (Metric.closedBall z₀ r) u ≠ 0 := by
              intro hD0
              have : (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u).toNat = 0 := by rw [hD0]; rfl
              exact hu this
            exact hsupp.coe_toFinset.symm ▸ Function.mem_support.mpr hD)
      rw [hsum]
      exact le_trans hDz (Finset.single_le_sum
        (f := fun u => (MeromorphicOn.divisor f (Metric.closedBall z₀ r) u).toNat) (s := s)
        (fun u _ => Nat.zero_le _) (by simpa [s, hsupp.coe_toFinset] using hz_supp))
    exact hcount

/-! ### 2. Rouché ⟸ principe de l'argument (PROUVÉ) -/

/-- **Théorème (PROUVÉ).** Rouché, forme « existence d'un zéro », découle du principe de
l'argument (stabilité) + le fait de comptage. Si `f` a un zéro au centre `z₀` et `|g−f| < |f|`
sur le bord, alors `g` a un zéro dans le disque. ∎ -/
theorem rouche_has_zero_of_argument_principle
    (f g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r))
    (hz₀ : f z₀ = 0)
    (h_lt : ∀ z : ℂ, ‖z - z₀‖ = r → ‖g z - f z‖ < ‖f z‖) :
    ∃ z : ℂ, ‖z - z₀‖ < r ∧ g z = 0 := by
  have hf_nozero : ∀ z : ℂ, ‖z - z₀‖ = r → f z ≠ 0 := by
    intro z hz hfz
    have hlt := h_lt z hz
    rw [hfz] at hlt
    have : ‖g z‖ < 0 := by simpa using hlt
    exact (not_lt_of_ge (norm_nonneg _)) this
  have hg_nozero : ∀ z : ℂ, ‖z - z₀‖ = r → g z ≠ 0 := by
    intro z hz hgz
    have hlt := h_lt z hz
    rw [hgz] at hlt
    have : ‖f z‖ < ‖f z‖ := by simpa using hlt
    exact (lt_irrefl _) this
  have hcount : zeroCount f z₀ r = zeroCount g z₀ r :=
    argument_principle_stability f g z₀ r hr hf hg h_lt
  have hpos : 1 ≤ zeroCount f z₀ r := by
    rw [zeroCount_pos_iff_has_zero f z₀ r hr hf hf_nozero]
    exact ⟨z₀, ⟨by simpa using hr, hz₀⟩⟩
  have hposg : 1 ≤ zeroCount g z₀ r := by
    rw [← hcount]
    exact hpos
  exact (zeroCount_pos_iff_has_zero g z₀ r hr hg hg_nozero).mp hposg

end
