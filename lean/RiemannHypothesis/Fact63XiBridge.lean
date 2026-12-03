/-
# Fact63XiBridge.lean — Étape B : la formule explicite de Riemann

Dé-axiomatisation de `Xi_complex_agrees` (faite dans `Fact65XiAgree.lean`) et,
à terme, de l'axiome explicite `fact62_Xi_is_Fourier_of_riemannPhi`. Objectif
de cette étape :

    completedRiemannZeta₀ (1/2 + i·t)  ==  Xi_function t / ...  (pont « explicit formula »)

Sous-objectifs :
  B1. Spécialisation de `fact62_completedRiemannZeta₀_symm` en `s = 1/2+it` :
      Λ₀(1/2+it) = ∫₁^∞ 2·θ(x)·x^{−3/4}·cos(½·t·log x) dx.
  B2. Première IPP (θ → θ′) sur (1,∞), terme de bord en x=1 et limite nulle en ∞.
  B3. Deuxième IPP (θ′ → (x^{3/2}θ′)′).
  B4. Constantes de bord via `fact64_theta_deriv_const` et reconstruction du `+½`.

-/
import RiemannHypothesis.Fact62
import RiemannHypothesis.Fact62Explicit
import RiemannHypothesis._fact64_ipp

open scoped BigOperators Real ComplexConjugate
open Complex MeasureTheory

noncomputable section

/-! ## B1. Spécialisation de la forme symétrique -/

/-- `exp` de la coercition d'un réel vaut la coercition de l'exponentielle réelle. -/
lemma xiBridge_exp_ofReal (z : ℝ) : Complex.exp (z : ℂ) = (Real.exp z : ℂ) := by
  exact (Complex.ofReal_exp z).symm

/-- `re((x:ℂ)^u) = x^{Re u}·cos(Im u · log x)` pour `x > 0` réel. -/
lemma xiBridge_cpow_re (x : ℝ) (hx : 0 < x) (u : ℂ) :
    ((x : ℂ) ^ u).re = x ^ (u.re : ℝ) * Real.cos (u.im * Real.log x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hx0le : 0 ≤ x := le_of_lt hx
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := by
    rw [← Complex.ofReal_log hx0le]
  rw [Complex.cpow_def_of_ne_zero hx0, hlog]
  let a : ℝ := u.re
  let b : ℝ := u.im
  have hu : (a : ℂ) + Complex.I * (b : ℂ) = u := by
    apply Complex.ext <;> simp [a, b]
  conv =>
    lhs
    rw [← hu]
  have hdist : (Real.log x : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)) =
      (Real.log x : ℂ) * (a : ℂ) + (Real.log x : ℂ) * (Complex.I * (b : ℂ)) := by
    ring
  calc
    (Complex.exp ((Real.log x : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)))).re
        = (Complex.exp ((Real.log x : ℂ) * (a : ℂ) +
            (Real.log x : ℂ) * (Complex.I * (b : ℂ)))).re := by rw [hdist]
    _ = (Complex.exp ((Real.log x : ℂ) * (a : ℂ)) *
          Complex.exp ((Real.log x : ℂ) * (Complex.I * (b : ℂ)))).re := by
          rw [Complex.exp_add]
    _ = x ^ a * Real.cos (b * Real.log x) := by
          have hf1 : Complex.exp ((Real.log x : ℂ) * (a : ℂ)) = ((x ^ a : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]
            rw [xiBridge_exp_ofReal]
            congr 1
            rw [Real.rpow_def_of_pos hx a]
          have hcomb : (Real.log x : ℂ) * (Complex.I * (b : ℂ)) =
              ((b * Real.log x : ℝ) : ℂ) * Complex.I := by
            rw [Complex.ofReal_mul]
            ring
          rw [hf1]
          rw [Complex.mul_re]
          have hre1 : (↑(x ^ a : ℝ) : ℂ).re = x ^ a := by simp
          have him1 : (↑(x ^ a : ℝ) : ℂ).im = 0 := by simp
          rw [hre1, him1]
          simp only [sub_zero, zero_mul]
          rw [hcomb]
          rw [Complex.exp_ofReal_mul_I_re (b * Real.log x)]
    _ = x ^ (u.re : ℝ) * Real.cos (u.im * Real.log x) := by
          rw [show a = u.re by rfl, show b = u.im by rfl]

/-- Pour `x > 0` réel et `u : ℂ` : `x^u + x^conj(u) = 2·x^{Re u}·cos(Im u · log x)` (réel). -/
lemma xiBridge_cpow_add_conj (x : ℝ) (hx : 0 < x) (u : ℂ) :
    (x : ℂ) ^ u + (x : ℂ) ^ (conj u) =
      Complex.ofReal (2 * x ^ (u.re : ℝ) * Real.cos (u.im * Real.log x)) := by
  have hx0le : 0 ≤ x := le_of_lt hx
  have harg : (x : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hx0le]
    exact ne_of_lt Real.pi_pos
  rw [Complex.cpow_conj (x : ℂ) u harg]
  rw [Complex.conj_ofReal]
  rw [Complex.add_conj]
  rw [xiBridge_cpow_re x hx u]
  congr 1
  ring

/-- **B1.** Spécialisation de `fact62_completedRiemannZeta₀_symm` en `s = 1/2+it` :
`Λ₀(1/2+it) = ∫₁^∞ 2·θ(x)·x^{−3/4}·cos(½·t·log x) dx`. -/
theorem xiBridge_completedZeta_specialize (t : ℝ) :
    completedRiemannZeta₀ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
      ∫ x : ℝ in Set.Ioi 1,
        Complex.ofReal ((2 : ℝ) * thetaFunction x * (x : ℝ) ^ (-3 / 4 : ℝ) *
          Real.cos ((1 / 2 : ℝ) * t * Real.log x)) := by
  rw [fact62_completedRiemannZeta₀_symm ((1 / 2 : ℂ) + Complex.I * (t : ℂ))]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : 0 < x := lt_trans zero_lt_one (Set.mem_Ioi.mp hx)
  rw [Fact62Explicit.fact62_cos_ident t x hx0]
  rw [show (-3 / 4 : ℂ) = ((-3 / 4 : ℝ) : ℂ) by norm_num]
  rw [← Complex.ofReal_cpow hx0.le]
  push_cast
  ring

