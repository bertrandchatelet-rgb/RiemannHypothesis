/-
# Fact62Derivation.lean — dérivation explicite du noyau `Φ`

Ce fichier formalise les premiers maillons de l'Annexe F de
`connes/proof_en_article.md` :

1. la série `riemannPhi` de `ZetaFunction.lean` coïncide avec la forme
   différentielle
   `Φ(v) = 2 e^{9v/2} θ''(e^{2v}) + 3 e^{5v/2} θ'(e^{2v})`
   de `Fact62Phi.lean` ;
2. la formule de renversement `x ↦ 1/x` pour `θ''` ;
3. la parité `Φ(-v) = Φ(v)` ;
4. le changement de variable `x = e^{2v}` dans `Xi_function`.

Les étapes 1–2 reposent uniquement sur la dérivation terme à terme de θ
(`Fact62.fact62_thetaFunction_deriv`, `Fact64IPP.fact64_thetaFunction'_deriv`)
et sur l'équation fonctionnelle de θ.
-/

import RiemannHypothesis.Fact62Phi

open scoped BigOperators Real Topology
open MeasureTheory

noncomputable section

namespace Fact62Derivation

/-- La série dérivée première de θ est sommable pour `x > 0`. -/
lemma summable_g62'_of_pos (x : ℝ) (hx : 0 < x) :
    Summable (fun n : ℕ => g62' n x) := by
  refine (fact62_summable_theta_deriv x hx).neg.congr ?_
  intro n
  by_cases hn : n = 0
  · simp [g62', hn]
  · simp only [g62', hn, ite_false]
    ring

/-- La série dérivée seconde de θ est sommable pour `x > 0`. -/
lemma summable_g62''_of_pos (x : ℝ) (hx : 0 < x) :
    Summable (fun n : ℕ => Fact64IPP.g62'' n x) := by
  refine (Fact64IPP.fact64_summable_theta_second_deriv x hx).congr ?_
  intro n
  by_cases hn : n = 0
  · simp [Fact64IPP.g62'', hn]
  · simp only [Fact64IPP.g62'', hn, ite_false]
    congr 1
    ring

/-- **Étape 1 de l'Annexe F.** La série de Riemann `riemannPhi` est exactement
la forme différentielle `Φ` obtenue en dérivant θ terme à terme :
`Φ(v) = 2 e^{9v/2} θ''(e^{2v}) + 3 e^{5v/2} θ'(e^{2v})`. -/
lemma riemannPhi_eq_Phi (v : ℝ) : riemannPhi v = Fact62Phi.Phi v := by
  have hx : 0 < Real.exp (2 * v) := Real.exp_pos _
  have hθ' : deriv thetaFunction (Real.exp (2 * v)) =
      ∑' n : ℕ, g62' n (Real.exp (2 * v)) := by
    simpa only [g62'] using
      (fact62_thetaFunction_deriv_eq (Real.exp (2 * v)) hx)
  have hθ'' : Fact64IPP.thetaFunction'' (Real.exp (2 * v)) =
      ∑' n : ℕ, Fact64IPP.g62'' n (Real.exp (2 * v)) := rfl
  have hs' : Summable (fun n : ℕ => g62' n (Real.exp (2 * v))) :=
    summable_g62'_of_pos _ hx
  have hs'' : Summable (fun n : ℕ => Fact64IPP.g62'' n (Real.exp (2 * v))) :=
    summable_g62''_of_pos _ hx
  unfold riemannPhi Fact62Phi.Phi
  rw [hθ', hθ'']
  rw [← tsum_mul_left, ← tsum_mul_left]
  rw [← (hs''.mul_left _).tsum_add (hs'.mul_left _)]
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · simp [g62', Fact64IPP.g62'', hn]
  · have harg : -((n : ℝ) ^ 2) * π * Real.exp (2 * v) =
        -(π * (n : ℝ) ^ 2 * Real.exp (2 * v)) := by ring
    simp only [g62', Fact64IPP.g62'', hn, ite_false, harg]
    ring

/-- L'image de `Ioi 0` par `v ↦ e^{2v}` est `Ioi 1`. -/
lemma image_exp_two_mul_Ioi :
    (fun v : ℝ => Real.exp (2 * v)) '' Set.Ioi 0 = Set.Ioi 1 := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Set.mem_Ioi]
    have hv0 : 0 < v := hv
    have hpos : 0 < 2 * v := by linarith
    simpa using (Real.exp_lt_exp.mpr hpos :
      Real.exp 0 < Real.exp (2 * v))
  · intro hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    refine ⟨Real.log x / 2, ?_, ?_⟩
    · rw [Set.mem_Ioi]
      have hlog : 0 < Real.log x := Real.log_pos hx1
      linarith
    · change Real.exp (2 * (Real.log x / 2)) = x
      rw [show 2 * (Real.log x / 2) = Real.log x by ring, Real.exp_log hx0]

/-- Dérivée de `v ↦ e^{2v}` le long de `Ioi 0`. -/
lemma hasDerivWithinAt_exp_two_mul (v : ℝ) :
    HasDerivWithinAt (fun w : ℝ => Real.exp (2 * w))
      (2 * Real.exp (2 * v)) (Set.Ioi 0) v := by
  have hlin : HasDerivAt (fun w : ℝ => 2 * w) 2 v :=
    hasDerivAt_const_mul (x := v) 2
  have h := (Real.hasDerivAt_exp (2 * v)).comp v hlin
  have h' : HasDerivAt (fun w : ℝ => Real.exp (2 * w))
      (2 * Real.exp (2 * v)) v := by
    simpa only [Function.comp_def, mul_comm] using h
  exact h'.hasDerivWithinAt

/-- `v ↦ e^{2v}` est injective sur `Ioi 0`. -/
lemma injOn_exp_two_mul_Ioi :
    Set.InjOn (fun v : ℝ => Real.exp (2 * v)) (Set.Ioi 0) := by
  intro a _ b _ hab
  have h2 : 2 * a = 2 * b := Real.exp_injective hab
  linarith

/-- Changement de variable `x = e^{2v}` dans une intégrale sur `Ioi 1`.

On utilise la formule générale de changement de variable pour les intégrales de
Lebesgue, qui ne requiert que la mesurabilité de l'ensemble, la dérivabilité,
l'injectivité et l'égalité des images. -/
lemma integral_comp_exp_two_mul_Ioi (g : ℝ → ℝ) :
    (∫ x in Set.Ioi 1, g x) =
      ∫ v in Set.Ioi 0, (2 * Real.exp (2 * v)) * g (Real.exp (2 * v)) := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f := fun v : ℝ => Real.exp (2 * v))
    (f' := fun v : ℝ => 2 * Real.exp (2 * v))
    measurableSet_Ioi (fun v _ => hasDerivWithinAt_exp_two_mul v)
    injOn_exp_two_mul_Ioi g
  rw [image_exp_two_mul_Ioi] at h
  calc
    (∫ x in Set.Ioi 1, g x) =
        ∫ v in Set.Ioi 0, |2 * Real.exp (2 * v)| •
          g (Real.exp (2 * v)) := h
    _ = ∫ v in Set.Ioi 0, (2 * Real.exp (2 * v)) * g (Real.exp (2 * v)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
      have hv0 : 0 < v := hv
      rw [abs_of_pos (by positivity), smul_eq_mul]

/-- Version « intégrabilité » du changement de variable `x = e^{2v}`. -/
lemma integrableOn_comp_exp_two_mul_Ioi {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 1)) :
    IntegrableOn (fun v : ℝ => (2 * Real.exp (2 * v)) * g (Real.exp (2 * v)))
      (Set.Ioi 0) := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := fun v : ℝ => Real.exp (2 * v))
    (f' := fun v : ℝ => 2 * Real.exp (2 * v))
    measurableSet_Ioi (fun v _ => hasDerivWithinAt_exp_two_mul v)
    injOn_exp_two_mul_Ioi g).mp (by simpa [image_exp_two_mul_Ioi] using hg)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : 0 < v := hv
  rw [abs_of_pos (by positivity), smul_eq_mul]

/-- **Étape 4 de l'Annexe F.** Après le changement de variable `x = e^{2v}`,
l'intégrale de Riemann pour `Xi_function` devient l'intégrale du noyau `Φ` :
`Ξ(t) = 4 ∫_0^∞ Φ(v) cos(t v) dv`. -/
lemma Xi_function_eq_integral_Phi (t : ℝ) :
    Xi_function t = 4 * ∫ v in Set.Ioi 0,
      Fact62Phi.Phi v * Real.cos (t * v) := by
  rw [Fact64Bounds.Xi_function_eq_integral_T]
  let g1 : ℝ → ℝ := fun x =>
    (x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
      Real.cos ((1 / 2) * t * Real.log x)
  let g2 : ℝ → ℝ := fun x =>
    (x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
      Real.cos ((1 / 2) * t * Real.log x)
  have h1 : (∫ x in Set.Ioi 1, g1 x) =
      ∫ v in Set.Ioi 0, (2 * Real.exp (2 * v)) * g1 (Real.exp (2 * v)) :=
    integral_comp_exp_two_mul_Ioi g1
  have h2 : (∫ x in Set.Ioi 1, g2 x) =
      ∫ v in Set.Ioi 0, (2 * Real.exp (2 * v)) * g2 (Real.exp (2 * v)) :=
    integral_comp_exp_two_mul_Ioi g2
  have hF1 : IntegrableOn
      (fun v : ℝ => (2 * Real.exp (2 * v)) * g1 (Real.exp (2 * v)))
      (Set.Ioi 0) :=
    integrableOn_comp_exp_two_mul_Ioi (Fact64Bounds.integrableOn_T1 t)
  have hF2 : IntegrableOn
      (fun v : ℝ => (2 * Real.exp (2 * v)) * g2 (Real.exp (2 * v)))
      (Set.Ioi 0) :=
    integrableOn_comp_exp_two_mul_Ioi (Fact64Bounds.integrableOn_T2 t)
  change 6 * (∫ x in Set.Ioi 1, g1 x) +
      4 * (∫ x in Set.Ioi 1, g2 x) =
    4 * ∫ v in Set.Ioi 0, Fact62Phi.Phi v * Real.cos (t * v)
  rw [h1, h2]
  rw [← integral_const_mul, ← integral_const_mul]
  rw [← integral_add (hF1.const_mul 6) (hF2.const_mul 4)]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have h14 : (Real.exp (2 * v)) ^ (1 / 4 : ℝ) = Real.exp (v / 2) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have h54 : (Real.exp (2 * v)) ^ (5 / 4 : ℝ) = Real.exp (5 * v / 2) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hlog : Real.log (Real.exp (2 * v)) = 2 * v := Real.log_exp _
  have hcos : Real.cos ((1 / 2) * t * Real.log (Real.exp (2 * v))) =
      Real.cos (t * v) := by
    rw [hlog]
    congr 1
    ring
  simp only [g1, g2, Fact62Phi.Phi, h14, h54, hcos]
  have e1 : Real.exp (v * 2) * Real.exp (v * (1 / 2)) =
      Real.exp (v * (5 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2' : Real.exp (v * 2) * Real.exp (v * (5 / 2)) =
      Real.exp (v * (9 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 (c : ℝ) : Real.exp (v * 2) * c * Real.exp (v * (5 / 2)) =
      c * Real.exp (v * (9 / 2)) := by
    calc
      Real.exp (v * 2) * c * Real.exp (v * (5 / 2)) =
          c * (Real.exp (v * 2) * Real.exp (v * (5 / 2))) := by ring
      _ = c * Real.exp (v * (9 / 2)) := by rw [e2']
  ring_nf
  rw [e1, e2]
  ring

/-- **Étape 3 de l'Annexe F.** La série `riemannPhi` est paire. -/
lemma riemannPhi_neg (v : ℝ) : riemannPhi (-v) = riemannPhi v := by
  rw [riemannPhi_eq_Phi, riemannPhi_eq_Phi, Fact62Phi.Phi_neg]

/-- Le noyau `Φ` est intégrable contre `cos (t v)` sur `Ioi 0`.
C'est la version « intégrabilité » de `Xi_function_eq_integral_Phi`, utile
pour manipuler le noyau `k = 4π Φ(2π·)` par transformée de Fourier. -/
lemma integrableOn_Phi_cos (t : ℝ) :
    IntegrableOn (fun v : ℝ => Fact62Phi.Phi v * Real.cos (t * v))
      (Set.Ioi 0) := by
  let g1 : ℝ → ℝ := fun x =>
    (x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
      Real.cos ((1 / 2) * t * Real.log x)
  let g2 : ℝ → ℝ := fun x =>
    (x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
      Real.cos ((1 / 2) * t * Real.log x)
  have hF1 : IntegrableOn
      (fun v : ℝ => (2 * Real.exp (2 * v)) * g1 (Real.exp (2 * v)))
      (Set.Ioi 0) :=
    integrableOn_comp_exp_two_mul_Ioi (Fact64Bounds.integrableOn_T1 t)
  have hF2 : IntegrableOn
      (fun v : ℝ => (2 * Real.exp (2 * v)) * g2 (Real.exp (2 * v)))
      (Set.Ioi 0) :=
    integrableOn_comp_exp_two_mul_Ioi (Fact64Bounds.integrableOn_T2 t)
  have hsum : IntegrableOn
      (fun v : ℝ =>
        6 * ((2 * Real.exp (2 * v)) * g1 (Real.exp (2 * v))) +
          4 * ((2 * Real.exp (2 * v)) * g2 (Real.exp (2 * v))))
      (Set.Ioi 0) :=
    (hF1.const_mul 6).add (hF2.const_mul 4)
  have hquarter : IntegrableOn
      (fun v : ℝ =>
        (1 / 4 : ℝ) *
          (6 * ((2 * Real.exp (2 * v)) * g1 (Real.exp (2 * v))) +
            4 * ((2 * Real.exp (2 * v)) * g2 (Real.exp (2 * v)))))
      (Set.Ioi 0) :=
    hsum.const_mul (1 / 4 : ℝ)
  refine hquarter.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have h14 : (Real.exp (2 * v)) ^ (1 / 4 : ℝ) = Real.exp (v / 2) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have h54 : (Real.exp (2 * v)) ^ (5 / 4 : ℝ) = Real.exp (5 * v / 2) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hlog : Real.log (Real.exp (2 * v)) = 2 * v := Real.log_exp _
  have hcos : Real.cos ((1 / 2) * t * Real.log (Real.exp (2 * v))) =
      Real.cos (t * v) := by
    rw [hlog]
    congr 1
    ring
  simp only [g1, g2, Fact62Phi.Phi, h14, h54, hcos]
  have e1 : Real.exp (v * 2) * Real.exp (v * (1 / 2)) =
      Real.exp (v * (5 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2' : Real.exp (v * 2) * Real.exp (v * (5 / 2)) =
      Real.exp (v * (9 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 (c : ℝ) : Real.exp (v * 2) * c * Real.exp (v * (5 / 2)) =
      c * Real.exp (v * (9 / 2)) := by
    calc
      Real.exp (v * 2) * c * Real.exp (v * (5 / 2)) =
          c * (Real.exp (v * 2) * Real.exp (v * (5 / 2))) := by ring
      _ = c * Real.exp (v * (9 / 2)) := by rw [e2']
  ring_nf
  rw [e1, e2]
  ring

/-- **Étape 5 de l'Annexe F.** Le noyau `Φ` étant pair, l'intégrale sur la
demi-droite se déduit de l'intégrale sur `ℝ` :
`∫_0^∞ Φ(v) cos(tv) dv = (1/2) ∫_ℝ Φ(v) cos(tv) dv`. -/
lemma integral_Phi_cos_eq_two_mul_integralOn_Ioi (t : ℝ) :
    (∫ v : ℝ, Fact62Phi.Phi v * Real.cos (t * v)) =
      2 * ∫ v in Set.Ioi 0, Fact62Phi.Phi v * Real.cos (t * v) := by
  let f : ℝ → ℝ := fun v => Fact62Phi.Phi v * Real.cos (t * v)
  have hf : ∀ x : ℝ, f |x| = f x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [abs_of_neg hx']
      dsimp only [f]
      rw [Fact62Phi.Phi_neg, show t * -x = -(t * x) by ring, Real.cos_neg]
  simpa only [hf] using (integral_comp_abs (f := f))

/-- **Étape 5 de l'Annexe F, forme intégrée.** En combinant la parité et le
changement de variable `v = 2πu`, on obtient
`∫_0^∞ Φ(v) cos(tv) dv = π ∫_ℝ Φ(2πu) cos(2πtu) du`. -/
lemma integralOn_Ioi_Phi_cos_eq_pi_mul (t : ℝ) :
    (∫ v in Set.Ioi 0, Fact62Phi.Phi v * Real.cos (t * v)) =
      (π : ℝ) * ∫ u : ℝ,
        Fact62Phi.Phi (2 * (π : ℝ) * u) *
          Real.cos (t * (2 * (π : ℝ) * u)) := by
  let f : ℝ → ℝ := fun v => Fact62Phi.Phi v * Real.cos (t * v)
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hscale :=
    Measure.integral_comp_inv_mul_left (g := f) ((2 * (π : ℝ))⁻¹)
  have hscale' : (∫ u : ℝ, f (2 * (π : ℝ) * u)) =
      (2 * (π : ℝ))⁻¹ * ∫ v : ℝ, f v := by
    simpa [inv_inv, abs_of_pos (inv_pos.mpr h2π), abs_of_pos Real.pi_pos,
      smul_eq_mul] using hscale
  have hfull : (∫ v : ℝ, f v) =
      (2 * (π : ℝ)) * ∫ u : ℝ, f (2 * (π : ℝ) * u) := by
    calc
      (∫ v : ℝ, f v) = (2 * (π : ℝ)) *
          ((2 * (π : ℝ))⁻¹ * ∫ v : ℝ, f v) := by
        field_simp [ne_of_gt h2π]
      _ = (2 * (π : ℝ)) * ∫ u : ℝ, f (2 * (π : ℝ) * u) := by
        rw [hscale']
  have hhalf' : (∫ v in Set.Ioi 0, f v) = (1 / 2 : ℝ) * ∫ v : ℝ, f v := by
    dsimp only [f]
    rw [integral_Phi_cos_eq_two_mul_integralOn_Ioi]
    ring
  change (∫ v in Set.Ioi 0, f v) =
    (π : ℝ) * ∫ u : ℝ, f (2 * (π : ℝ) * u)
  rw [hhalf', hfull]
  ring

end Fact62Derivation
