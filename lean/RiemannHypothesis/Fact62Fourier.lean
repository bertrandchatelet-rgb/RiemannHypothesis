/-
# Fact62Fourier.lean — Fact 6.2 par transformée de Fourier du noyau explicite

Ce fichier dé-axiomatise `fact62_Xi_is_Fourier_of_riemannPhi` en combinant :

* l'identité intégrale `Xi_function_eq_integral_Phi` de `Fact62Derivation` ;
* la parité `Φ(-v) = Φ(v)` ;
* l'intégrabilité du noyau `Φ` sur `Ioi 0` (déduite des bornes de
  `Fact64Bounds`) ;
* un calcul élémentaire de transformée de Fourier d'une fonction paire.

Le résultat est l'identité
`Ξ(t) = ∫_ℝ 4π Φ(2πu) cos(2π t u) du`, dont la partie imaginaire est nulle.
-/

import RiemannHypothesis.Fact62Derivation

open scoped BigOperators Real Topology
open MeasureTheory Complex

noncomputable section

namespace Fact62Fourier

/-- Le noyau `k = 4π Φ(2π·)` est pair. -/
lemma fact62FourierK_neg (u : ℝ) : fact62FourierK (-u) = fact62FourierK u := by
  unfold fact62FourierK
  have h : 2 * (π : ℝ) * (-u) = -(2 * (π : ℝ) * u) := by ring
  rw [h, Fact62Derivation.riemannPhi_neg]

/-- Le noyau `k = 4π Φ(2π·)` est intégrable sur `Ioi 0`. -/
lemma integrableOn_fact62FourierK_Ioi :
    IntegrableOn fact62FourierK (Set.Ioi 0) := by
  have hPhi : IntegrableOn (fun v : ℝ => Fact62Phi.Phi v) (Set.Ioi 0) := by
    simpa using Fact62Derivation.integrableOn_Phi_cos 0
  have hscaled : IntegrableOn
      (fun u : ℝ => Fact62Phi.Phi (2 * (π : ℝ) * u)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ => Fact62Phi.Phi v) 0
      (by positivity : (0 : ℝ) < 2 * π)).mpr (by simpa using hPhi)
  refine (hscaled.const_mul (4 * (π : ℝ))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _hu
  show (4 * (π : ℝ)) * Fact62Phi.Phi (2 * (π : ℝ) * u) = fact62FourierK u
  unfold fact62FourierK
  rw [Fact62Derivation.riemannPhi_eq_Phi]

/-- Le noyau `k = 4π Φ(2π·)` est intégrable sur `Iic 0` (par parité). -/
lemma integrableOn_fact62FourierK_Iic :
    IntegrableOn fact62FourierK (Set.Iic 0) := by
  have hpos := integrableOn_fact62FourierK_Ioi
  have hposIci : IntegrableOn fact62FourierK (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos
  have hmap : (volume.restrict (Set.Ici 0)).map (fun x : ℝ => -x) =
      volume.restrict (Set.Iic 0) := by
    conv => rhs; rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
      measurableEmbedding_neg.restrict_map]
    simp
  rw [IntegrableOn, ← hmap,
    (measurableEmbedding_neg (α := ℝ)).integrable_map_iff]
  refine hposIci.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u _hu
  exact (fact62FourierK_neg u).symm

/-- Le noyau `k = 4π Φ(2π·)` est intégrable sur `ℝ`. -/
lemma integrable_fact62FourierK : Integrable fact62FourierK := by
  have hpos := integrableOn_fact62FourierK_Ioi
  have hneg := integrableOn_fact62FourierK_Iic
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hneg, hpos⟩

/-- **Forme intégrale sur `ℝ`.** Combinaison des étapes 2 et 3 : après passage
à la droite réelle par parité et changement de variable `v = 2πu`, l'identité
de Riemann s'écrit directement avec le noyau `fact62FourierK = 4π Φ(2π·)` :
`Ξ(t) = ∫_ℝ 4π Φ(2πu) cos(2πtu) du`. -/
theorem Xi_function_eq_integral_fact62FourierK_cos (t : ℝ) :
    Xi_function t =
      ∫ u : ℝ, fact62FourierK u * Real.cos (2 * (π : ℝ) * t * u) := by
  rw [Fact62Derivation.Xi_function_eq_integral_Phi,
    Fact62Derivation.integralOn_Ioi_Phi_cos_eq_pi_mul]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with u
  unfold fact62FourierK
  rw [Fact62Derivation.riemannPhi_eq_Phi]
  rw [show 2 * (π : ℝ) * t * u = t * (2 * (π : ℝ) * u) by ring]
  ring

/-- Calcul explicite de la transformée de Fourier du noyau pair `k` :
`𝓕 k (t) = 4 ∫_0^∞ Φ(v) cos(t v) dv`, le résultat étant réel. -/
lemma fourierTransform_fact62FourierK (t : ℝ) :
    fourierTransform fact62FourierK (Complex.ofReal t) =
      ((4 * ∫ v in Set.Ioi 0, Fact62Phi.Phi v * Real.cos (t * v) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun u =>
    (fact62FourierK u : ℂ) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I *
        Complex.ofReal t * Complex.ofReal u)
  have hkC : Integrable (fun u : ℝ => (fact62FourierK u : ℂ)) :=
    integrable_fact62FourierK.ofReal
  have hexp_meas : AEStronglyMeasurable
      (fun u : ℝ => Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I *
        Complex.ofReal t * Complex.ofReal u)) volume := by
    fun_prop
  have hexp_bound : ∀ᵐ u ∂volume,
      ‖Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I *
        Complex.ofReal t * Complex.ofReal u)‖ ≤ 1 := by
    filter_upwards with u
    have harg : (2 : ℂ) * Complex.ofReal π * Complex.I *
        Complex.ofReal t * Complex.ofReal u =
        (Complex.ofReal (2 * (π : ℝ) * u * t)) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hFint : Integrable F := by
    simpa only [F, mul_assoc] using hkC.mul_bdd hexp_meas hexp_bound
  have hFint_Ioi : IntegrableOn F (Set.Ioi 0) := hFint.integrableOn
  have hFint_Iic : IntegrableOn F (Set.Iic 0) := hFint.integrableOn
  have hFneg_Ioi : IntegrableOn (fun u : ℝ => F (-u)) (Set.Ioi 0) :=
    hFint.comp_neg.integrableOn
  have hsplit : ∫ u, F u = (∫ u in Set.Ioi 0, F u) +
      (∫ u in Set.Iic 0, F u) := by
    have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) (μ := volume)
      measurableSet_Ioi hFint
    rw [show (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 by ext u; simp] at h
    exact h.symm
  have hneg : ∫ u in Set.Iic 0, F u = ∫ u in Set.Ioi 0, F (-u) := by
    simpa using (integral_comp_neg_Ioi 0 F).symm
  have hI : ∫ u, F u = ∫ u in Set.Ioi 0, (F u + F (-u)) := by
    rw [hsplit, hneg]
    exact (integral_add hFint_Ioi hFneg_Ioi).symm
  have hpair : ∀ u : ℝ, F u + F (-u) =
      2 * ((fact62FourierK u : ℂ) *
        (Real.cos (2 * (π : ℝ) * u * t) : ℂ)) := by
    intro u
    have hargpos : (2 : ℂ) * Complex.ofReal π * Complex.I *
        Complex.ofReal t * Complex.ofReal u =
        (Complex.ofReal (2 * (π : ℝ) * u * t)) * Complex.I := by
      push_cast
      ring
    have hargneg : (2 : ℂ) * Complex.ofReal π * Complex.I *
        Complex.ofReal t * Complex.ofReal (-u) =
        -((Complex.ofReal (2 * (π : ℝ) * u * t)) * Complex.I) := by
      push_cast
      ring
    have htrig : Complex.exp
          ((Complex.ofReal (2 * (π : ℝ) * u * t)) * Complex.I) +
        Complex.exp (-((Complex.ofReal (2 * (π : ℝ) * u * t)) * Complex.I)) =
        2 * (Real.cos (2 * (π : ℝ) * u * t) : ℂ) := by
      have hnegarg : -((Complex.ofReal (2 * (π : ℝ) * u * t)) * Complex.I) =
          (-Complex.ofReal (2 * (π : ℝ) * u * t)) * Complex.I := by ring
      rw [hnegarg, ← Complex.two_cos, ← Complex.ofReal_cos]
    simp only [F, fact62FourierK_neg, hargpos, hargneg]
    rw [← mul_add, htrig]
    ring
  have hpoint : ∫ u in Set.Ioi 0, (F u + F (-u)) =
      ∫ u in Set.Ioi 0,
        2 * ((fact62FourierK u : ℂ) *
          (Real.cos (2 * (π : ℝ) * u * t) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _hu => hpair u)
  have hreal : (∫ u in Set.Ioi 0,
        (fact62FourierK u : ℂ) * (Real.cos (2 * (π : ℝ) * u * t) : ℂ)) =
      ((∫ u in Set.Ioi 0,
        fact62FourierK u * Real.cos (2 * (π : ℝ) * u * t) : ℝ) : ℂ) := by
    calc
      (∫ u in Set.Ioi 0,
          (fact62FourierK u : ℂ) * (Real.cos (2 * (π : ℝ) * u * t) : ℂ)) =
          ∫ u in Set.Ioi 0,
            ((fact62FourierK u * Real.cos (2 * (π : ℝ) * u * t) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun u _hu => ?_)
        push_cast
        ring
      _ = ((∫ u in Set.Ioi 0,
            fact62FourierK u * Real.cos (2 * (π : ℝ) * u * t) : ℝ) : ℂ) := by
        exact integral_ofReal
  have hmain : ∫ u, F u =
      2 * ((∫ u in Set.Ioi 0,
        fact62FourierK u * Real.cos (2 * (π : ℝ) * u * t) : ℝ) : ℂ) := by
    rw [hI, hpoint, integral_const_mul, hreal]
  have hscale : (∫ u in Set.Ioi 0,
        fact62FourierK u * Real.cos (2 * (π : ℝ) * u * t)) =
      2 * ∫ v in Set.Ioi 0, Fact62Phi.Phi v * Real.cos (t * v) := by
    calc
      (∫ u in Set.Ioi 0,
          fact62FourierK u * Real.cos (2 * (π : ℝ) * u * t)) =
          ∫ u in Set.Ioi 0,
            (4 * (π : ℝ)) *
              (Fact62Phi.Phi (2 * (π : ℝ) * u) *
                Real.cos (t * (2 * (π : ℝ) * u))) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun u _hu => ?_)
        unfold fact62FourierK
        rw [Fact62Derivation.riemannPhi_eq_Phi]
        rw [show 2 * (π : ℝ) * u * t = t * (2 * (π : ℝ) * u) by ring]
        ring
      _ = (4 * (π : ℝ)) * ∫ u in Set.Ioi 0,
            Fact62Phi.Phi (2 * (π : ℝ) * u) *
              Real.cos (t * (2 * (π : ℝ) * u)) := by
        rw [integral_const_mul]
      _ = (4 * (π : ℝ)) * ((2 * (π : ℝ))⁻¹ *
            ∫ v in Set.Ioi 0, Fact62Phi.Phi v * Real.cos (t * v)) := by
        rw [integral_comp_mul_left_Ioi
          (fun v : ℝ => Fact62Phi.Phi v * Real.cos (t * v)) 0
          (b := 2 * (π : ℝ)) (by positivity)]
        simp only [mul_zero, smul_eq_mul]
      _ = 2 * ∫ v in Set.Ioi 0, Fact62Phi.Phi v * Real.cos (t * v) := by
        have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
  calc
    fourierTransform fact62FourierK (Complex.ofReal t) = ∫ u, F u := rfl
    _ = 2 * ((∫ u in Set.Ioi 0,
          fact62FourierK u * Real.cos (2 * (π : ℝ) * u * t) : ℝ) : ℂ) :=
      hmain
    _ = 2 * ((2 * ∫ v in Set.Ioi 0,
          Fact62Phi.Phi v * Real.cos (t * v) : ℝ) : ℂ) := by
      rw [hscale]
    _ = ((4 * ∫ v in Set.Ioi 0,
          Fact62Phi.Phi v * Real.cos (t * v) : ℝ) : ℂ) := by
      push_cast
      ring

/-- **Fact 6.2, forme explicite, démontrée.** `Ξ` est la transformée de
Fourier du noyau `fact62FourierK = 4π Φ(2π·)`. -/
theorem fact62_Xi_is_Fourier_of_riemannPhi (t : ℝ) :
    Xi_function t =
        (fourierTransform fact62FourierK (Complex.ofReal t)).re ∧
      (fourierTransform fact62FourierK (Complex.ofReal t)).im = 0 := by
  have hF := fourierTransform_fact62FourierK t
  constructor
  · rw [hF]
    simpa using (Fact62Derivation.Xi_function_eq_integral_Phi t)
  · rw [hF]
    simp

/-- **Fact 6.2, forme existentielle.** Conséquence immédiate de la forme
explicite avec `k = fact62FourierK`. -/
theorem fact62_Xi_is_Fourier_of_k :
    ∃ k : ℝ → ℝ, ∀ t : ℝ,
      Xi_function t = (fourierTransform k (Complex.ofReal t)).re ∧
        (fourierTransform k (Complex.ofReal t)).im = 0 :=
  ⟨fact62FourierK, fact62_Xi_is_Fourier_of_riemannPhi⟩

end Fact62Fourier

/-- Root-namespace alias preserving the historical interface of Fact 6.2. -/
theorem fact62_Xi_is_Fourier_of_riemannPhi (t : ℝ) :
    Xi_function t =
        (fourierTransform fact62FourierK (Complex.ofReal t)).re ∧
      (fourierTransform fact62FourierK (Complex.ofReal t)).im = 0 :=
  Fact62Fourier.fact62_Xi_is_Fourier_of_riemannPhi t

/-- Root-namespace alias preserving the historical existential interface. -/
theorem fact62_Xi_is_Fourier_of_k :
    ∃ k : ℝ → ℝ, ∀ t : ℝ,
      Xi_function t = (fourierTransform k (Complex.ofReal t)).re ∧
        (fourierTransform k (Complex.ofReal t)).im = 0 :=
  Fact62Fourier.fact62_Xi_is_Fourier_of_k
