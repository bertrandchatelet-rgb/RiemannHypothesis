import Mathlib
import RiemannHypothesis.ZetaFunction

/-!
# Fact 6.2 — le pont θ ↔ zêta complétée (partie **prouvée**)

Ce module formalise la partie **analytique** du *Fact 6.2* de A. Connes
(arXiv:2602.04022, §6.2) : l'identité de Riemann (1859) reliant la fonction θ de Jacobi
à la zêta complétée.

On y établit, **sans aucun `sorry`**, la chaîne :

```
thetaFunction (θ = Σ_{n≥1} e^{−πn²x})  ←E1→  jacobiTheta (mathlib)
                                              │
                             completedRiemannZeta₀ = ½ · mellin(f_modif)(s/2)   (E2a)
                                              │
                    f_modif = 1_{>1}·2θ + 1_{0..1}·(1 + 2θ − t^{−1/2})           (E2b)
                                              │
                    θ(1/x) = √x·θ(x) + (√x−1)/2                                  (Poisson)
                    1 + 2θ(t) − t^{−1/2} = 2t^{−1/2}θ(1/t)                       (symétrisation)
```

Le seul morceau **non encore formalisé en Lean** de Fact 6.2 est la *formule
explicite* finale (2 intégrations par parties + changement de variable, reliant
cette transformée de Mellin à l'intégrale de Riemann `Xi_function`). Une
démonstration mathématique complète de ce passage est donnée dans
`proof_en_article.md`, **Annexe F** ; il reste à la transcrire en Lean.

La partie **Hermite** de l'Annexe F (F.16, F.17 et l'unicité de F.5) est, elle,
formalisée dans `RiemannHypothesis/Fact62Hermite.lean` : `h_combination` y est
écrite comme combinaison linéaire de `h₀` et `h₄`, son intégrale est nulle, et
toute combinaison linéaire de `h₀` et `h₄` d'intégrale nulle en est un multiple
scalaire. Voir `Fact62Hermite.h_combination_eq`,
`Fact62Hermite.integral_h_combination` et
`Fact62Hermite.eq_smul_h_combination_of_integral_eq_zero`.
-/

open scoped BigOperators Real
open Complex MeasureTheory

/-- Simplification de l'exposant : `π·I·(n+1)²·(I·x) = -π·(n+1)²·x`. -/
lemma fact62_exp_comm_I (n : ℕ) (x : ℝ) :
    π * I * ((n : ℂ) + 1) ^ 2 * (I * (x : ℂ)) = -π * ((n : ℂ) + 1) ^ 2 * (x : ℂ) := by
  calc
    π * I * ((n : ℂ) + 1) ^ 2 * (I * (x : ℂ))
        = π * ((n : ℂ) + 1) ^ 2 * (I * I) * (x : ℂ) := by ring
    _ = π * ((n : ℂ) + 1) ^ 2 * (-1) * (x : ℂ) := by rw [Complex.I_mul_I]
    _ = -π * ((n : ℂ) + 1) ^ 2 * (x : ℂ) := by ring

/-- `exp(π·I·(n+1)²·(I·x)) = Real.exp(-π·(n+1)²·x)` (cast en ℂ). -/
lemma fact62_cexp_neg_pi_sq (n : ℕ) (x : ℝ) :
    Complex.exp (π * I * ((n : ℂ) + 1) ^ 2 * (I * (x : ℂ))) =
      (Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x) : ℂ) := by
  rw [fact62_exp_comm_I]
  have harg : (-π * ((n : ℂ) + 1) ^ 2 * (x : ℂ)) =
      Complex.ofReal (-Real.pi * ((n : ℝ) + 1) ^ 2 * x) := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    · simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [harg]
  exact (Complex.ofReal_exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x)).symm

/-- **E1 (pont θ).** Pour `x > 0`, la fonction θ du projet (Σ_{n≥1} e^{−πn²x}) coïncide
avec la θ de Jacobi de mathlib : `thetaFunction x = (jacobiTheta (I·x) − 1)/2`. -/
lemma fact62_thetaFunction_eq_jacobiTheta (x : ℝ) (hx : 0 < x) :
    (thetaFunction x : ℂ) = (jacobiTheta (I * x) - 1) / 2 := by
  have hτ : 0 < (I * (x : ℂ)).im := by
    rw [Complex.I_mul_im]
    exact hx
  have hJ := hasSum_nat_jacobiTheta (τ := I * (x : ℂ)) hτ
  have hJ' : HasSum (fun n : ℕ => (Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x) : ℂ))
      ((jacobiTheta (I * (x : ℂ)) - 1) / 2) := by
    convert hJ using 1
    ext n
    exact (fact62_cexp_neg_pi_sq n x).symm
  let g : ℕ → ℂ := fun m => (if m = 0 then (0 : ℂ) else (Real.exp (-Real.pi * (m : ℝ) ^ 2 * x) : ℂ))
  have hshift : HasSum (fun n : ℕ => g (n + 1)) ((jacobiTheta (I * (x : ℂ)) - 1) / 2) := by
    simpa [g] using hJ'
  have hg0 : g 0 = 0 := by simp [g]
  have hg : HasSum g ((jacobiTheta (I * (x : ℂ)) - 1) / 2) := by
    exact (hasSum_nat_add_iff' (f := g) (k := 1)).1 (by simpa [hg0] using hshift)
  have htsum_g : (∑' m : ℕ, g m) = (jacobiTheta (I * (x : ℂ)) - 1) / 2 := hg.tsum_eq
  have hθ : (thetaFunction x : ℂ) = ∑' m : ℕ, g m := by
    unfold thetaFunction g
    rw [Complex.ofReal_tsum]
    congr 1 with m
    by_cases hm : m = 0 <;> simp [hm, Complex.ofReal_zero]
    congr 1
    ring
  rw [hθ, htsum_g]

/-- **E2a.** La zêta complétée sans pôles est, par définition, la moitié de la transformée de
Mellin du noyau modifié `f_modif`. C'est un simple dépliage de définitions. -/
lemma fact62_completedRiemannZeta₀_eq_mellin (s : ℂ) :
    completedRiemannZeta₀ s =
      (mellin (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (s / 2)) / 2 := by
  rfl

/-- Le noyau `cosKernel 0` (θ de Jacobi sur l'axe imaginaire) : `cosKernel 0 x = jacobiTheta (I·x)`. -/
lemma fact62_cosKernel_zero_eq_jacobiTheta (x : ℝ) :
    Complex.ofReal (HurwitzZeta.cosKernel (0 : UnitAddCircle) x) = jacobiTheta (I * (x : ℂ)) := by
  have h := HurwitzZeta.cosKernel_def (0 : ℝ) x
  simpa using (h.trans (jacobiTheta_eq_jacobiTheta₂ (I * (x : ℂ))).symm)

/-- **E2b.** Le noyau modifié `f_modif` de la paire de Riemann, exprimé via `thetaFunction` :
- sur `x > 1` : `f_modif x = 2·θ(x)` ;
- sur `0 < x < 1` : `f_modif x = 1 + 2·θ(x) − x^{-1/2}`. -/
lemma fact62_f_modif_eq_theta (x : ℝ) :
    (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x =
      (Set.Ioi 1).indicator (fun _ : ℝ => (2 * thetaFunction x : ℂ)) x +
        (Set.Ioo 0 1).indicator
          (fun _ : ℝ => ((1 : ℂ) + 2 * (thetaFunction x : ℂ) - Complex.ofReal (x ^ (-(1 / 2 : ℝ))))) x := by
  simp [WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, HurwitzZeta.evenKernel_eq_cosKernel_of_zero]
  congr 1
  · by_cases h : x ∈ Set.Ioi 1 <;> simp [h]
    have hx : 0 < x := lt_trans zero_lt_one (Set.mem_Ioi.mp h)
    rw [fact62_cosKernel_zero_eq_jacobiTheta]
    rw [fact62_thetaFunction_eq_jacobiTheta x hx]
    ring
  · by_cases h : x ∈ Set.Ioo 0 1 <;> simp [h]
    have hx : 0 < x := (Set.mem_Ioo.mp h).1
    rw [fact62_cosKernel_zero_eq_jacobiTheta]
    rw [fact62_thetaFunction_eq_jacobiTheta x hx]
    ring

/-- **Pont ℝ.** `cosKernel 0 x = 1 + 2·θ(x)` (version réelle), pour `x > 0`. -/
lemma fact62_cosKernel_zero_eq_theta (x : ℝ) (hx : 0 < x) :
    HurwitzZeta.cosKernel 0 x = 1 + 2 * thetaFunction x := by
  apply Complex.ofReal_inj.mp
  calc
    Complex.ofReal (HurwitzZeta.cosKernel 0 x) = jacobiTheta (I * (x : ℂ)) :=
      fact62_cosKernel_zero_eq_jacobiTheta x
    _ = Complex.ofReal (1 + 2 * thetaFunction x) := by
      rw [Complex.ofReal_add, Complex.ofReal_mul]
      rw [fact62_thetaFunction_eq_jacobiTheta x hx]
      norm_num
      ring

/-- **Équation fonctionnelle de θ** : `θ(1/x) = √x·θ(x) + (√x − 1)/2`, pour `x > 0`.
Forme de Poisson pour ψ = θ (déduite de `evenKernel_functional_equation`). -/
lemma fact62_thetaFunction_functional_equation (x : ℝ) (hx : 0 < x) :
    thetaFunction (1 / x) = Real.sqrt x * thetaFunction x + (Real.sqrt x - 1) / 2 := by
  have hfe := HurwitzZeta.evenKernel_functional_equation (0 : UnitAddCircle) x
  have hfe' : HurwitzZeta.cosKernel 0 x = 1 / (x : ℝ) ^ (1 / 2 : ℝ) * HurwitzZeta.cosKernel 0 (1 / x) := by
    simpa [HurwitzZeta.evenKernel_eq_cosKernel_of_zero] using hfe
  have h1 : HurwitzZeta.cosKernel 0 x = 1 + 2 * thetaFunction x := fact62_cosKernel_zero_eq_theta x hx
  have h2 : HurwitzZeta.cosKernel 0 (1 / x) = 1 + 2 * thetaFunction (1 / x) :=
    fact62_cosKernel_zero_eq_theta (1 / x) (one_div_pos.mpr hx)
  rw [h1, h2] at hfe'
  have hpow : 1 / (x : ℝ) ^ (1 / 2 : ℝ) = 1 / Real.sqrt x := by
    rw [← Real.sqrt_eq_rpow x]
  rw [hpow] at hfe'
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hx)] at hfe'
  nlinarith

/-- **Symétrisation (cœur de l'étape 4).** Pour `0 < t`, le morceau `(0,1)` du noyau
modifié se réécrit via la forme de Poisson :
`1 + 2θ(t) − t^{−1/2} = 2·t^{−1/2}·θ(1/t)`. -/
lemma fact62_kernel_symmetrized (t : ℝ) (ht : 0 < t) :
    1 + 2 * thetaFunction t - 1 / Real.sqrt t = 2 * (1 / Real.sqrt t) * thetaFunction (1 / t) := by
  have hfe := fact62_thetaFunction_functional_equation (1 / t) (one_div_pos.mpr ht)
  have h_t : 1 / (1 / t) = t := by field_simp [ne_of_gt ht]
  rw [h_t] at hfe
  have hsqrt : Real.sqrt (1 / t) = 1 / Real.sqrt t := by
    rw [one_div, Real.sqrt_inv, ← one_div]
  rw [hsqrt] at hfe
  nlinarith

/-- Changement de variable `u = t⁻¹` sur `(0,1)` : pour `a : ℂ` et `f : ℝ → ℂ`,
`∫_{Ioo 0 1} t^a · f(t⁻¹) dt = ∫_{Ioi 1} u^(-a-2) · f(u) du`.

C'est l'étape de symétrisation au niveau de l'intégrale (théorie de la mesure), via
`integral_image_eq_integral_abs_deriv_smul` appliqué à `x ↦ x⁻¹` sur `(0,1)` (image `(1,∞)`). -/
lemma fact62_integral_comp_inv_Ioo (a : ℂ) (f : ℝ → ℂ) :
    (∫ (t : ℝ) in Set.Ioo 0 1, (t : ℂ) ^ a * f t⁻¹) =
      ∫ (u : ℝ) in Set.Ioi 1, (u : ℂ) ^ (-a - 2) * f u := by
  have himg : (fun x : ℝ => x⁻¹) '' Set.Ioo 0 1 = Set.Ioi 1 := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 : 0 < x := (Set.mem_Ioo.mp hx).1
      have hx1 : x < 1 := (Set.mem_Ioo.mp hx).2
      exact Set.mem_Ioi.mpr ((one_lt_inv₀ hx0).mpr hx1)
    · intro hu
      have hu1 : 1 < u := Set.mem_Ioi.mp hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu1
      refine ⟨u⁻¹, Set.mem_Ioo.mpr ⟨inv_pos.mpr hu0, ?_⟩, by simp⟩
      exact (inv_lt_one₀ hu0).mpr hu1
  let g : ℝ → ℂ := fun u => (u : ℂ) ^ (-a - 2) * f u
  have hcov := integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo 0 1) (hs := measurableSet_Ioo)
    (f := fun x : ℝ => x⁻¹) (f' := fun x : ℝ => -((x : ℝ) ^ 2)⁻¹)
    (hf' := fun x hx => (hasDerivAt_inv (ne_of_gt (Set.mem_Ioo.mp hx).1)).hasDerivWithinAt)
    (hf := fun x _ y _ hxy => inv_inj.mp (by simpa using hxy))
    (g := g)
  rw [himg] at hcov
  change (∫ (t : ℝ) in Set.Ioo 0 1, (t : ℂ) ^ a * f t⁻¹) = ∫ (u : ℝ) in Set.Ioi 1, g u
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have ht0 : 0 < t := (Set.mem_Ioo.mp ht).1
  have ht_ne : (t : ℝ) ≠ 0 := ne_of_gt ht0
  change (t : ℂ) ^ a * f t⁻¹ = |(-((t : ℝ) ^ 2)⁻¹)| • g (t⁻¹)
  simp only [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg t)]
  change (t : ℂ) ^ a * f t⁻¹ = ((t : ℝ) ^ 2)⁻¹ • g (t⁻¹)
  dsimp [g]
  have harg : ((t : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt ht0)]
    exact Real.pi_ne_zero.symm
  have hcpow : Complex.ofReal ((t : ℝ)⁻¹) ^ (-a - 2) = (t : ℂ) ^ (a + 2) := by
    rw [Complex.ofReal_inv]
    rw [Complex.inv_cpow _ _ harg]
    rw [show -a - 2 = -(a + 2) by ring]
    rw [Complex.cpow_neg, inv_inv]
  rw [hcpow]
  have hpow : Complex.ofReal (((t : ℝ) ^ 2)⁻¹) * (t : ℂ) ^ (a + 2) = (t : ℂ) ^ a := by
    have hbase : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht_ne
    have h1 : Complex.ofReal (((t : ℝ) ^ 2)⁻¹) = (t : ℂ) ^ (-2 : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_pow]
      rw [← Complex.cpow_natCast, ← Complex.cpow_neg]
      congr 1
    rw [h1, ← Complex.cpow_add _ _ hbase]
    congr 1
    ring
  rw [← mul_assoc, hpow]

/-- **Découpage de l'intégrale de Mellin de `f_modif`** en `(1,∞) ⊔ (0,1)`. -/
lemma fact62_mellin_fmodif_split (s : ℂ) :
    mellin (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (s / 2) =
      (∫ (t : ℝ) in Set.Ioi 1, (t : ℂ) ^ (s / 2 - 1) * (2 * thetaFunction t : ℂ)) +
        (∫ (t : ℝ) in Set.Ioo 0 1,
          (t : ℂ) ^ (s / 2 - 1) * ((1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ))))) := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (s / 2 - 1) • P.f_modif t
  have hconv : IntegrableOn g (Set.Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
  unfold mellin
  have hg_eq : (fun t : ℝ => g t) =
      (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) *
        ((Set.Ioi 1).indicator (fun _ : ℝ => (2 * thetaFunction t : ℂ)) t +
          (Set.Ioo 0 1).indicator
            (fun _ : ℝ => ((1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ))))) t)) := by
    funext t
    dsimp [g]
    rw [fact62_f_modif_eq_theta t]
  rw [hg_eq]
  have hdistrib : (∫ (t : ℝ) in Set.Ioi 0,
        (t : ℂ) ^ (s / 2 - 1) *
          ((Set.Ioi 1).indicator (fun _ : ℝ => (2 * thetaFunction t : ℂ)) t +
            (Set.Ioo 0 1).indicator
              (fun _ : ℝ => ((1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ))))) t)) =
      ∫ (t : ℝ) in Set.Ioi 0,
        ((t : ℂ) ^ (s / 2 - 1) * (Set.Ioi 1).indicator (fun _ : ℝ => (2 * thetaFunction t : ℂ)) t +
          (t : ℂ) ^ (s / 2 - 1) * (Set.Ioo 0 1).indicator
            (fun _ : ℝ => ((1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ))))) t) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => by ring)
  rw [hdistrib]
  rw [integral_add]
  · congr 1
    · have h1 : (∫ (a : ℝ) in Set.Ioi 0, (a : ℂ) ^ (s / 2 - 1) * (Set.Ioi 1).indicator (fun _ : ℝ => (2 * thetaFunction a : ℂ)) a) =
          ∫ (a : ℝ) in Set.Ioi 0, (Set.Ioi 1).indicator (fun x : ℝ => (x : ℂ) ^ (s / 2 - 1) * (2 * thetaFunction x : ℂ)) a := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun a _ => ?_)
        by_cases ha : a ∈ Set.Ioi 1 <;> simp [ha]
      rw [h1, setIntegral_indicator measurableSet_Ioi]
      exact setIntegral_congr_set (μ := volume) (by filter_upwards with x; simp)
    · have h2 : (∫ (a : ℝ) in Set.Ioi 0, (a : ℂ) ^ (s / 2 - 1) * (Set.Ioo 0 1).indicator
            (fun _ : ℝ => ((1 : ℂ) + 2 * (thetaFunction a : ℂ) - Complex.ofReal (a ^ (-(1 / 2 : ℝ))))) a) =
          ∫ (a : ℝ) in Set.Ioi 0, (Set.Ioo 0 1).indicator (fun x : ℝ => (x : ℂ) ^ (s / 2 - 1) *
            ((1 : ℂ) + 2 * (thetaFunction x : ℂ) - Complex.ofReal (x ^ (-(1 / 2 : ℝ))))) a := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun a _ => ?_)
        by_cases ha : a ∈ Set.Ioo 0 1 <;> simp [ha]
      rw [h2, setIntegral_indicator measurableSet_Ioo]
      exact setIntegral_congr_set (μ := volume) (by filter_upwards with x; simp)
  · have hind1 : IntegrableOn ((Set.Ioi 1).indicator g) (Set.Ioi 0) :=
      hconv.indicator measurableSet_Ioi
    exact hind1.congr_fun (by
      intro t _ht
      by_cases h : t ∈ Set.Ioi 1
      · calc
          (Set.Ioi 1).indicator g t = g t := by simp [h]
          _ = (t : ℂ) ^ (s / 2 - 1) * (2 * thetaFunction t : ℂ) := by
            dsimp [g]
            have hfm : P.f_modif t = (2 * thetaFunction t : ℂ) := by
              rw [fact62_f_modif_eq_theta t]
              have hnot : t ∉ Set.Ioo 0 1 := by
                intro h'
                linarith [Set.mem_Ioi.mp h, (Set.mem_Ioo.mp h').2]
              simp [Set.mem_Ioi.mp h, hnot]
            rw [hfm]
          _ = (t : ℂ) ^ (s / 2 - 1) * (Set.Ioi 1).indicator (fun _ : ℝ => (2 * thetaFunction t : ℂ)) t := by
            simp [h]
      · simp [g, h]) measurableSet_Ioi
  · have hind2 : IntegrableOn ((Set.Ioo 0 1).indicator g) (Set.Ioi 0) :=
      hconv.indicator measurableSet_Ioo
    exact hind2.congr_fun (by
      intro t _ht
      by_cases h : t ∈ Set.Ioo 0 1
      · calc
          (Set.Ioo 0 1).indicator g t = g t := by simp [h]
          _ = (t : ℂ) ^ (s / 2 - 1) *
              ((1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ)))) := by
            dsimp [g]
            have hfm : P.f_modif t =
                ((1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ)))) := by
              rw [fact62_f_modif_eq_theta t]
              have hnot : t ∉ Set.Ioi 1 := by
                intro h'
                linarith [(Set.mem_Ioo.mp h).2, Set.mem_Ioi.mp h']
              simp [h, hnot]
            rw [hfm]
          _ = (t : ℂ) ^ (s / 2 - 1) * (Set.Ioo 0 1).indicator
                (fun _ : ℝ => ((1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ))))) t := by
            simp [h]
      · simp [g, h]) measurableSet_Ioi



/-- **Forme symétrique intégrale** de la zêta complétée :
`completedRiemannZeta₀ s = ∫₁^∞ θ(t)·(t^{s/2−1} + t^{(1−s)/2−1}) dt`. -/
lemma fact62_completedRiemannZeta₀_symm (s : ℂ) :
    completedRiemannZeta₀ s =
      ∫ (t : ℝ) in Set.Ioi 1, (thetaFunction t : ℂ) *
        ((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) := by
  rw [fact62_completedRiemannZeta₀_eq_mellin, fact62_mellin_fmodif_split]
  have hsecond : (∫ (t : ℝ) in Set.Ioo 0 1,
        (t : ℂ) ^ (s / 2 - 1) * ((1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ))))) =
      ∫ (u : ℝ) in Set.Ioi 1, (u : ℂ) ^ ((1 - s) / 2 - 1) * (2 * thetaFunction u : ℂ) := by
    have hk : (∫ (t : ℝ) in Set.Ioo 0 1,
          (t : ℂ) ^ (s / 2 - 1) * ((1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ))))) =
        ∫ (t : ℝ) in Set.Ioo 0 1,
          (t : ℂ) ^ (s / 2 - 3 / 2) * (2 * thetaFunction (1 / t) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      have ht0 : 0 < t := (Set.mem_Ioo.mp ht).1
      have hks := fact62_kernel_symmetrized t ht0
      have hpow : Complex.ofReal (t ^ (-(1 / 2 : ℝ))) = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
        simpa using Complex.ofReal_cpow (le_of_lt ht0) (-(1 / 2 : ℝ))
      have hsqrt : t ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt t := by
        rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
        ring
      have hks_real : 1 + 2 * thetaFunction t - t ^ (-(1 / 2 : ℝ)) =
          2 * (t ^ (-(1 / 2 : ℝ))) * thetaFunction (1 / t) := by
        rw [hsqrt, hks]
      have hks' : ((1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ)))) =
          2 * Complex.ofReal (t ^ (-(1 / 2 : ℝ))) * (thetaFunction (1 / t) : ℂ) := by
        calc
          (1 : ℂ) + 2 * (thetaFunction t : ℂ) - Complex.ofReal (t ^ (-(1 / 2 : ℝ)))
              = Complex.ofReal (1 + 2 * thetaFunction t - t ^ (-(1 / 2 : ℝ))) := by
                norm_num [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
          _ = Complex.ofReal (2 * (t ^ (-(1 / 2 : ℝ))) * thetaFunction (1 / t)) := by rw [hks_real]
          _ = 2 * Complex.ofReal (t ^ (-(1 / 2 : ℝ))) * (thetaFunction (1 / t) : ℂ) := by
                simp [Complex.ofReal_mul]
      rw [hks']
      rw [hpow]
      have hbase : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht0)
      calc
        (t : ℂ) ^ (s / 2 - 1) * (2 * (t : ℂ) ^ (-(1 / 2 : ℂ)) * (thetaFunction (1 / t) : ℂ))
            = (t : ℂ) ^ (s / 2 - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ)) * (2 * (thetaFunction (1 / t) : ℂ)) := by ring
        _ = (t : ℂ) ^ (s / 2 - 3 / 2) * (2 * (thetaFunction (1 / t) : ℂ)) := by
              have hc : (t : ℂ) ^ (s / 2 - 1) * (t : ℂ) ^ (-(1 / 2 : ℂ)) = (t : ℂ) ^ (s / 2 - 3 / 2) := by
                rw [← Complex.cpow_add _ _ hbase]
                congr 1
                ring
              rw [hc]
        _ = (t : ℂ) ^ (s / 2 - 3 / 2) * (2 * thetaFunction (1 / t) : ℂ) := by rfl
    rw [hk]
    have hexp : -(s / 2 - 3 / 2) - 2 = (1 - s) / 2 - 1 := by ring
    rw [← hexp]
    rw [← fact62_integral_comp_inv_Ioo (a := s / 2 - 3 / 2) (f := fun t => (2 * thetaFunction t : ℂ))]
    congr 1
    ext t
    rw [one_div]
  rw [hsecond]
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (s / 2 - 1) • P.f_modif t
  have hconv_s : IntegrableOn g (Set.Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
  have hconv_1s : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((1 - s) / 2 - 1) • P.f_modif t) (Set.Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin ((1 - s) / 2)).1
  have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s / 2 - 1) * (2 * thetaFunction t : ℂ)) (Set.Ioi 1) := by
    have hmono : IntegrableOn g (Set.Ioi 1) := hconv_s.mono_set (by intro x hx; exact lt_trans zero_lt_one (Set.mem_Ioi.mp hx))
    refine hmono.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    dsimp [g]
    have hfm : P.f_modif t = (2 * thetaFunction t : ℂ) := by
      rw [fact62_f_modif_eq_theta t]
      have hnot : t ∉ Set.Ioo 0 1 := by intro h'; linarith [ht1, (Set.mem_Ioo.mp h').2]
      simp [ht1, hnot]
    rw [hfm]
  have hB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((1 - s) / 2 - 1) * (2 * thetaFunction t : ℂ)) (Set.Ioi 1) := by
    have hmono : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((1 - s) / 2 - 1) • P.f_modif t) (Set.Ioi 1) :=
      hconv_1s.mono_set (by intro x hx; exact lt_trans zero_lt_one (Set.mem_Ioi.mp hx))
    refine hmono.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have hfm : P.f_modif t = (2 * thetaFunction t : ℂ) := by
      rw [fact62_f_modif_eq_theta t]
      have hnot : t ∉ Set.Ioo 0 1 := by intro h'; linarith [ht1, (Set.mem_Ioo.mp h').2]
      simp [ht1, hnot]
    change (t : ℂ) ^ ((1 - s) / 2 - 1) * P.f_modif t = (t : ℂ) ^ ((1 - s) / 2 - 1) * (2 * thetaFunction t : ℂ)
    rw [hfm]
  rw [← integral_add hA hB]
  have hdistrib : (∫ (t : ℝ) in Set.Ioi 1, (t : ℂ) ^ (s / 2 - 1) * (2 * thetaFunction t : ℂ) +
        (t : ℂ) ^ ((1 - s) / 2 - 1) * (2 * thetaFunction t : ℂ)) / 2 =
      ∫ (t : ℝ) in Set.Ioi 1, (thetaFunction t : ℂ) *
        ((t : ℂ) ^ (s / 2 - 1) + (t : ℂ) ^ ((1 - s) / 2 - 1)) := by
    rw [← integral_div (2 : ℂ)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  exact hdistrib

/-! ### Sommabilité et dérivée de la fonction θ (préparation de l'IPP du Fact 6.4) -/

open Filter

/-- Sommabilité de la série des dérivées de la fonction θ :
`Σ_{n} n²·π·e^{−πn²ε}`. La preuve domine cette série par la série θ
`Σ π·e^{−πn²(ε/2)}`, elle-même sommable grâce à `hasSum_nat_jacobiTheta`. -/
lemma fact62_summable_theta_deriv (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => (n : ℝ)^2 * π * Real.exp (-π * (n : ℝ)^2 * ε)) := by
  let b : ℝ := π * ε / 2
  have hb : 0 < b := by positivity
  -- 1. La série θ de Jacobi (indice n ≥ 1) est sommable.
  have hτ : 0 < (I * ((ε / 2) : ℂ)).im := by
    rw [Complex.I_mul_im]
    simpa [Complex.ofReal_re] using half_pos hε
  have hsum := hasSum_nat_jacobiTheta (τ := I * ((ε / 2) : ℂ)) hτ
  have hg : HasSum (fun n : ℕ => (Real.exp (-π * ((n : ℝ) + 1)^2 * (ε / 2)) : ℂ))
      ((jacobiTheta (I * ((ε / 2) : ℂ)) - 1) / 2) := by
    convert hsum using 1
    ext n
    simpa [Complex.ofReal_div] using (fact62_cexp_neg_pi_sq n (ε / 2)).symm
  -- 2. Réflexion ℝ/ℂ : la série réelle correspondante est sommable.
  have hθ_shift_norm : Summable (fun n : ℕ =>
      ‖Real.exp (-π * ((n : ℝ) + 1)^2 * (ε / 2))‖) := by
    simpa only [Complex.norm_real] using hg.summable.norm
  have hθ_shift : Summable (fun n : ℕ => Real.exp (-π * ((n : ℝ) + 1)^2 * (ε / 2))) :=
    Summable.of_norm hθ_shift_norm
  have hθ : Summable (fun n : ℕ => Real.exp (-π * (n : ℝ)^2 * (ε / 2))) := by
    refine (summable_nat_add_iff (f := fun n : ℕ => Real.exp (-π * (n : ℝ)^2 * (ε / 2))) 1).mp ?_
    exact Summable.congr hθ_shift (fun n => by
      congr 1
      push_cast
      ring)
  -- 3. Décroissance polynomiale × exponentielle : x²·e^{−bx} → 0.
  have hlim : Tendsto (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-b * x)) atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb
  have hlt : ∀ᶠ x : ℝ in atTop, x ^ (2 : ℝ) * Real.exp (-b * x) < 1 :=
    hlim.eventually (Iio_mem_nhds zero_lt_one)
  have hlim_nat : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 : ℝ) * Real.exp (-b * (n : ℝ))) atTop
      (nhds 0) :=
    hlim.comp tendsto_natCast_atTop_atTop
  have hlt_nat : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 : ℝ) * Real.exp (-b * (n : ℝ)) < 1 :=
    hlim_nat.eventually (Iio_mem_nhds zero_lt_one)
  -- 4. Domination de la série dérivée.
  have hle : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ)^2 * π * Real.exp (-π * (n : ℝ)^2 * ε)‖ ≤
        π * Real.exp (-π * (n : ℝ)^2 * (ε / 2)) := by
    filter_upwards [hlt_nat] with n hn
    have hn2 : (n : ℝ)^2 * Real.exp (-b * (n : ℝ)) < 1 := by
      simpa [Real.rpow_natCast] using hn
    have hbase : (n : ℝ)^2 < Real.exp (b * (n : ℝ)) := by
      have hmm := mul_lt_mul_of_pos_right hn2 (Real.exp_pos (b * (n : ℝ)))
      have hprod : Real.exp (-(b * (n : ℝ))) * Real.exp (b * (n : ℝ)) = 1 := by
        rw [← Real.exp_add, show -(b * (n : ℝ)) + b * (n : ℝ) = 0 by ring, Real.exp_zero]
      simpa [mul_assoc, hprod] using hmm
    have hexp_le : Real.exp (b * (n : ℝ)) ≤ Real.exp (b * (n : ℝ)^2) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left
        (by simpa [sq] using (show (n : ℝ) ≤ (n : ℝ) * (n : ℝ) by exact_mod_cast Nat.le_mul_self n))
        hb.le
    have hn₂_le_exp : (n : ℝ)^2 ≤ Real.exp (b * (n : ℝ)^2) := hbase.le.trans hexp_le
    have hn₂_e : (n : ℝ)^2 * Real.exp (-b * (n : ℝ)^2) ≤ 1 := by
      have hmm := mul_le_mul_of_nonneg_right hn₂_le_exp (Real.exp_pos (-b * (n : ℝ)^2)).le
      have hprod : Real.exp (b * (n : ℝ)^2) * Real.exp (-(b * (n : ℝ)^2)) = 1 := by
        rw [← Real.exp_add, show b * (n : ℝ)^2 + -(b * (n : ℝ)^2) = 0 by ring, Real.exp_zero]
      simpa [mul_assoc, hprod] using hmm
    have hnonneg : 0 ≤ (n : ℝ)^2 * π * Real.exp (-π * (n : ℝ)^2 * ε) := by positivity
    have hexp_split : Real.exp (-π * (n : ℝ)^2 * ε) =
        Real.exp (-b * (n : ℝ)^2) * Real.exp (-b * (n : ℝ)^2) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [b]
      ring_nf
    calc
      ‖(n : ℝ)^2 * π * Real.exp (-π * (n : ℝ)^2 * ε)‖
          = (n : ℝ)^2 * π * Real.exp (-π * (n : ℝ)^2 * ε) := by
            rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      _ = π * ((n : ℝ)^2 * Real.exp (-b * (n : ℝ)^2)) *
              Real.exp (-b * (n : ℝ)^2) := by
            rw [hexp_split]
            ring
      _ ≤ π * 1 * Real.exp (-b * (n : ℝ)^2) := by
            gcongr
      _ = π * Real.exp (-π * (n : ℝ)^2 * (ε / 2)) := by
            rw [mul_one]
            refine congrArg (fun z : ℝ => π * Real.exp z) ?_
            dsimp only [b]
            ring_nf
  -- 5. Test de comparaison.
  exact Summable.of_norm_bounded_eventually_nat (hθ.mul_left π) hle

/-- La série θ décalée `Σ_{n≥1} e^{−π(n+1)²ε}` est sommable. -/
lemma fact62_summable_theta_shift (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => Real.exp (-π * ((n : ℝ) + 1)^2 * ε)) := by
  have hτ : 0 < (I * (ε : ℂ)).im := by
    rw [Complex.I_mul_im]
    simpa [Complex.ofReal_re] using hε
  have hsum := hasSum_nat_jacobiTheta (τ := I * (ε : ℂ)) hτ
  have hg : HasSum (fun n : ℕ => (Real.exp (-π * ((n : ℝ) + 1)^2 * ε) : ℂ))
      ((jacobiTheta (I * (ε : ℂ)) - 1) / 2) := by
    convert hsum using 1
    ext n
    simpa using (fact62_cexp_neg_pi_sq n ε).symm
  have hθ_shift_norm : Summable (fun n : ℕ => ‖Real.exp (-π * ((n : ℝ) + 1)^2 * ε)‖) := by
    simpa only [Complex.norm_real] using hg.summable.norm
  exact Summable.of_norm hθ_shift_norm

/-- La série θ `Σ_{n} e^{−πn²ε}` est sommable pour `ε > 0`. -/
lemma fact62_summable_theta (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => Real.exp (-π * (n : ℝ)^2 * ε)) := by
  refine (summable_nat_add_iff (f := fun n : ℕ => Real.exp (-π * (n : ℝ)^2 * ε)) 1).mp ?_
  exact Summable.congr (fact62_summable_theta_shift ε hε) (fun n => by
    congr 1
    push_cast
    ring)

noncomputable section

/-- Terme général de la série de θ : `g62 n y = 0` si `n = 0`, sinon `e^{−n²πy}`. -/
def g62 (n : ℕ) (y : ℝ) : ℝ :=
  if n = 0 then 0 else Real.exp (-((n : ℝ)^2) * π * y)

/-- Dérivée en `y` du terme `g62 n y`. -/
def g62' (n : ℕ) (y : ℝ) : ℝ :=
  if n = 0 then 0 else -((n : ℝ)^2) * π * Real.exp (-((n : ℝ)^2) * π * y)

/-- Dérivée de chaque terme de la série θ. -/
lemma fact62_g_deriv (n : ℕ) (y : ℝ) : HasDerivAt (g62 n) (g62' n y) y := by
  by_cases hn : n = 0
  · subst n
    change HasDerivAt (fun _ : ℝ => 0) 0 y
    exact hasDerivAt_const y (0 : ℝ)
  · have hg_eq : g62 n = fun z : ℝ => Real.exp (-((n : ℝ)^2) * π * z) := by
      ext z
      simp only [g62]
      rw [ite_eq_right hn]
    have hg'_eq : g62' n y = -((n : ℝ)^2) * π * Real.exp (-((n : ℝ)^2) * π * y) := by
      simp only [g62']
      rw [ite_eq_right hn]
    rw [hg_eq, hg'_eq]
    have hexp := (hasDerivAt_const_mul (x := y) (-((n : ℝ)^2) * π : ℝ)).exp
    simpa [mul_comm, mul_left_comm, mul_assoc] using hexp

/-- Domination de la dérivée `g62' n y` sur `x/2 < y`. -/
lemma fact62_g'_bound (x : ℝ) (n : ℕ) (y : ℝ) (hy : x / 2 < y) :
    ‖g62' n y‖ ≤ π * (n : ℝ)^2 * Real.exp (-π * (n : ℝ)^2 * (x / 2)) := by
  by_cases hn : n = 0
  · subst n
    norm_num [g62']
  · have hg' : g62' n y = -(((n : ℝ)^2) * π * Real.exp (-((n : ℝ)^2) * π * y)) := by
      simp only [g62']
      rw [ite_eq_right hn]
      ring
    have hprod_nonneg : 0 ≤ ((n : ℝ)^2) * π * Real.exp (-((n : ℝ)^2) * π * y) := by positivity
    have hnorm : ‖g62' n y‖ = ((n : ℝ)^2) * π * Real.exp (-((n : ℝ)^2) * π * y) := by
      rw [hg', Real.norm_eq_abs, abs_neg, abs_of_nonneg hprod_nonneg]
    rw [hnorm]
    have hπnn : 0 ≤ π * (n : ℝ)^2 := by positivity
    have hxy : x / 2 ≤ y := hy.le
    have hle_exp : Real.exp (-((n : ℝ)^2) * π * y) ≤
        Real.exp (-π * (n : ℝ)^2 * (x / 2)) := by
      apply Real.exp_le_exp.mpr
      have harg : π * (n : ℝ)^2 * (x / 2) ≤ π * (n : ℝ)^2 * y :=
        mul_le_mul_of_nonneg_left hxy hπnn
      nlinarith [harg]
    have hle_mul : π * (n : ℝ)^2 * Real.exp (-((n : ℝ)^2) * π * y) ≤
        π * (n : ℝ)^2 * Real.exp (-π * (n : ℝ)^2 * (x / 2)) :=
      mul_le_mul_of_nonneg_left hle_exp hπnn
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle_mul

/-- **E1-dérivée.** Pour `x > 0`, `thetaFunction` est dérivable en `x` et
`thetaFunction' x = ∑' n, g62' n x`. -/
lemma fact62_thetaFunction_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt thetaFunction (∑' n : ℕ, g62' n x) x := by
  let u : ℕ → ℝ := fun n => π * (n : ℝ)^2 * Real.exp (-π * (n : ℝ)^2 * (x / 2))
  have hu : Summable u := by
    simpa [u, mul_comm, mul_left_comm, mul_assoc] using
      fact62_summable_theta_deriv (x / 2) (half_pos hx)
  have hg : ∀ n y, y ∈ Set.Ioi (x / 2) → HasDerivAt (g62 n) (g62' n y) y := by
    intro n y _
    exact fact62_g_deriv n y
  have hg' : ∀ n y, y ∈ Set.Ioi (x / 2) → ‖g62' n y‖ ≤ u n := by
    intro n y hy
    exact fact62_g'_bound x n y (Set.mem_Ioi.mp hy)
  have hy₀ : x ∈ Set.Ioi (x / 2) := Set.mem_Ioi.mpr (half_lt_self hx)
  have hg0 : Summable (fun n : ℕ => g62 n x) := by
    refine (summable_nat_add_iff (f := fun n : ℕ => g62 n x) 1).mp ?_
    exact Summable.congr (fact62_summable_theta_shift x hx) (fun n => by
      simp only [g62]
      rw [ite_eq_right (Nat.succ_ne_zero n)]
      congr 1
      push_cast
      ring_nf)
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (u := u) (g := g62) (g' := g62') (t := Set.Ioi (x / 2)) (y₀ := x) (y := x)
    hu isOpen_Ioi isPreconnected_Ioi hg hg' hy₀ hg0 hy₀
  change HasDerivAt (fun z : ℝ => thetaFunction z) (∑' n : ℕ, g62' n x) x
  simpa only [thetaFunction, g62] using hderiv

/-- Forme explicite de `deriv thetaFunction x` pour `x > 0`. -/
lemma fact62_thetaFunction_deriv_eq (x : ℝ) (hx : 0 < x) :
    deriv thetaFunction x =
      ∑' n : ℕ, if n = 0 then 0 else -((n : ℝ)^2) * π * Real.exp (-((n : ℝ)^2) * π * x) := by
  have hd := fact62_thetaFunction_deriv x hx
  rw [hd.deriv]
  apply tsum_congr
  intro n
  by_cases hn : n = 0 <;> simp [g62', hn]

end
