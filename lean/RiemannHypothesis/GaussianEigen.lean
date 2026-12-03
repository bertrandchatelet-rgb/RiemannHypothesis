/-
# GaussianEigen.lean — hC est vecteur propre de la transformée de Fourier (𝓕 hC = hC)

Machinerie technique pour boucler la voie A (« troncature dure ») de `fourier_hC_eq_hC`
(PoissonH.lean). Objectif : montrer que `hC(x) = (π²x²(2πx²−3)e^{-πx²} : ℂ)` vérifie
`𝓕 hC = hC` (valeur propre 1), en passant par la gaussienne réelle `r x = e^{-πx²}`
puis en remontant à la gaussienne complexe `g x = cexp(-πx²)` via `Complex.ofReal`.

Contenu (0 `sorry`) :

- `gauss_self`               : auto-dualité `𝓕 g = g` (via `fourier_gaussian_pi`).
- `deriv_r`, `iteratedDeriv_two_r/three_r/four_r` : dérivées réelles de `r`.
- `deriv_ofReal_comp`        : LE levier — `deriv (ofReal ∘ f) = ofReal ∘ deriv f`
                               (via `HasDerivAt.scomp`, la règle de chaîne à valeurs
                               dans un espace vectoriel).
- `iteratedDeriv_ofReal`     : remontée aux dérivées itérées complexes.
- `integrable_iteratedDeriv_g` : `iteratedDeriv n g` intégrable (dérivées polynomiales
                               × gaussienne, via `integrable_rpow_mul_exp_neg_mul_sq`).
- `fourier_iteratedDeriv_g`  : `𝓕 (iteratedDeriv n g) = (2πix)ⁿ g` (via
                               `Real.fourier_iteratedDeriv` + `gauss_self`).
- `fourier_add`, `fourier_smul_const` : linéarité de `𝓕` au niveau intégral.
- `fourier_hC_eq_hC`         : `𝓕 hC = hC` par assemblage `hC = (1/8π) g⁗ + (3/4) g″`.
-/

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open Real Complex MeasureTheory
open scoped FourierTransform

namespace ScratchP

noncomputable def r (x : ℝ) : ℝ := Real.exp (-(π : ℝ) * x ^ 2)
noncomputable def g (x : ℝ) : ℂ := Complex.exp (-(π : ℂ) * (x : ℂ) ^ 2)

lemma g_eq_ofReal_r (x : ℝ) : g x = (r x : ℂ) := by
  unfold g r
  rw [Complex.ofReal_exp]
  congr 1
  norm_num [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg]

lemma gauss_self : 𝓕 g = g := by
  have h := fourier_gaussian_pi (b := (1 : ℂ)) (by norm_num : 0 < (1 : ℂ).re)
  ext t
  have ht := congrFun h t
  change 𝓕 g t = g t
  unfold g
  rw [show (fun x : ℝ => cexp (-(π : ℂ) * (x : ℂ) ^ 2)) = (fun x : ℝ => cexp (-(π : ℂ) * 1 * (x : ℂ) ^ 2)) by
    funext x; ring_nf]
  rw [ht]
  rw [Complex.one_cpow]
  ring_nf

lemma deriv_r (x : ℝ) : deriv r x = -(2 * (π : ℝ)) * x * r x := by
  unfold r
  have hf : HasDerivAt (fun y : ℝ => -(π : ℝ) * y ^ 2) (-(2 * (π : ℝ)) * x) x := by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa [two_mul] using (hasDerivAt_pow (𝕜 := ℝ) 2 x)
    simpa [mul_assoc, mul_comm, mul_left_comm, neg_mul] using (hsq.const_mul (-(π : ℝ)))
  have h := (Real.hasDerivAt_exp (-(π : ℝ) * x ^ 2)).comp x hf
  have hd := h.deriv
  simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using hd

lemma deriv_mul_r (P : ℝ → ℝ) (hP : Differentiable ℝ P) :
    deriv (fun y => P y * r y) = fun x => (deriv P x + P x * (-(2 * (π : ℝ)) * x)) * r x := by
  funext x
  have hPr : HasDerivAt (fun y => P y * r y) (deriv P x * r x + P x * deriv r x) x := by
    have h1 : HasDerivAt P (deriv P x) x := (hP x).hasDerivAt
    have h2 : HasDerivAt r (deriv r x) x := by
      exact (by unfold r; fun_prop : DifferentiableAt ℝ r x).hasDerivAt
    exact h1.mul h2
  have hd := hPr.deriv
  rw [hd]
  rw [deriv_r]
  ring

lemma iteratedDeriv_two_r : iteratedDeriv 2 r = fun x => (4 * (π : ℝ)^2 * x^2 - 2 * (π : ℝ)) * r x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [show deriv r = fun y => -(2 * (π : ℝ)) * y * r y by funext y; exact deriv_r y]
  rw [deriv_mul_r (fun y => -(2 * (π : ℝ)) * y) (by fun_prop)]
  funext x
  have hd : deriv (fun y : ℝ => -(2 * (π : ℝ)) * y) x = -(2 * (π : ℝ)) := by
    have h : HasDerivAt (fun y : ℝ => -(2 * (π : ℝ)) * y) (-(2 * (π : ℝ))) x := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) x).const_mul (-(2 * (π : ℝ)))
    exact h.deriv
  rw [hd]
  ring

lemma hasDerivAt_const_mul_pow (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => c * y ^ n) (c * (n : ℝ) * x ^ (n - 1)) x := by
  simpa only [mul_assoc] using (hasDerivAt_pow (𝕜 := ℝ) n x).const_mul c

lemma iteratedDeriv_three_r : iteratedDeriv 3 r = fun x => (12 * (π : ℝ)^2 * x - 8 * (π : ℝ)^3 * x^3) * r x := by
  rw [iteratedDeriv_succ]
  rw [iteratedDeriv_two_r]
  rw [deriv_mul_r (fun y => 4 * (π : ℝ)^2 * y^2 - 2 * (π : ℝ)) (by fun_prop)]
  funext x
  have hd : deriv (fun y : ℝ => 4 * (π : ℝ)^2 * y^2 - 2 * (π : ℝ)) x = 8 * (π : ℝ)^2 * x := by
    have h1 : HasDerivAt (fun y : ℝ => 4 * (π : ℝ)^2 * y^2) (8 * (π : ℝ)^2 * x) x := by
      convert hasDerivAt_const_mul_pow (4 * (π : ℝ)^2) 2 x using 1
      · ring
    have h2 : HasDerivAt (fun y : ℝ => (2 * (π : ℝ))) (0 : ℝ) x := by
      simpa using (hasDerivAt_const (c := 2 * (π : ℝ)) (x := x))
    have h := (h1.sub h2).deriv
    convert h using 1
    · rfl
    · ring
  rw [hd]
  ring

lemma iteratedDeriv_four_r : iteratedDeriv 4 r = fun x => (16 * (π : ℝ)^4 * x^4 - 48 * (π : ℝ)^3 * x^2 + 12 * (π : ℝ)^2) * r x := by
  rw [iteratedDeriv_succ]
  rw [iteratedDeriv_three_r]
  rw [deriv_mul_r (fun y => 12 * (π : ℝ)^2 * y - 8 * (π : ℝ)^3 * y^3) (by fun_prop)]
  funext x
  have hd : deriv (fun y : ℝ => 12 * (π : ℝ)^2 * y - 8 * (π : ℝ)^3 * y^3) x = 12 * (π : ℝ)^2 - 24 * (π : ℝ)^3 * x^2 := by
    have h1 : HasDerivAt (fun y : ℝ => 12 * (π : ℝ)^2 * y) (12 * (π : ℝ)^2) x := by
      simpa [pow_one, pow_zero, one_mul, mul_one] using hasDerivAt_const_mul_pow (12 * (π : ℝ)^2) 1 x
    have h2 : HasDerivAt (fun y : ℝ => 8 * (π : ℝ)^3 * y^3) (24 * (π : ℝ)^3 * x^2) x := by
      convert hasDerivAt_const_mul_pow (8 * (π : ℝ)^3) 3 x using 1
      · ring
    have h := (h1.sub h2).deriv
    convert h using 1
    · rfl
  rw [hd]
  ring

lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := by
  have h : HasFDerivAt (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) x :=
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).hasFDerivAt
  have h' := h.hasDerivAt
  convert h' using 1
  · ext y; rfl
  · rfl

lemma deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) (hf : DifferentiableAt ℝ f x) :
    deriv (fun y => (f y : ℂ)) x = Complex.ofReal (deriv f x) := by
  have hcomp := (hasDerivAt_ofReal (f x)).scomp x hf.hasDerivAt
  have hd := hcomp.deriv
  simpa [smul_eq_mul, Function.comp_def] using hd

lemma contDiff_r : ContDiff ℝ (⊤ : ℕ∞) r := by unfold r; fun_prop

lemma iteratedDeriv_ofReal (n : ℕ) :
    iteratedDeriv n (fun y => (r y : ℂ)) = fun x => Complex.ofReal (iteratedDeriv n r x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    rw [ih]
    funext x
    exact deriv_ofReal_comp (iteratedDeriv n r) x
      ((contDiff_r.of_le (by simp)).differentiable_iteratedDeriv' n x)

lemma iteratedDeriv_two_g : iteratedDeriv 2 g = fun x => Complex.ofReal (iteratedDeriv 2 r x) := by
  rw [show g = fun y => (r y : ℂ) by funext y; exact g_eq_ofReal_r y]
  exact iteratedDeriv_ofReal 2

lemma iteratedDeriv_four_g : iteratedDeriv 4 g = fun x => Complex.ofReal (iteratedDeriv 4 r x) := by
  rw [show g = fun y => (r y : ℂ) by funext y; exact g_eq_ofReal_r y]
  exact iteratedDeriv_ofReal 4

lemma integrable_pow_mul_r (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * r x) volume := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (π : ℝ)) Real.pi_pos
    (s := (k : ℝ)) (by have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
  convert h using 1
  ext x
  simp only [r, Real.rpow_natCast]

lemma integrable_poly_mul_r (P : Polynomial ℝ) :
    Integrable (fun x : ℝ => P.eval x * r x) volume := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      have hadd : (fun x : ℝ => (p + q).eval x * r x)
          = (fun x : ℝ => p.eval x * r x) + (fun x : ℝ => q.eval x * r x) := by
        funext x; rw [Polynomial.eval_add, add_mul]; simp only [Pi.add_apply]
      rw [hadd]; exact hp.add hq
  | monomial n a =>
      have hmono : (fun x : ℝ => (Polynomial.monomial n a).eval x * r x)
          = fun x : ℝ => a * (x ^ n * r x) := by
        funext x; rw [Polynomial.eval_monomial]; ring
      rw [hmono]
      exact (integrable_pow_mul_r n).const_mul a

lemma iteratedDeriv_poly_r (n : ℕ) :
    ∃ P : Polynomial ℝ, iteratedDeriv n r = fun x => P.eval x * r x := by
  induction n with
  | zero => exact ⟨1, by funext x; simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P.derivative - Polynomial.C (2 * (π : ℝ)) * Polynomial.X * P, ?_⟩
    rw [iteratedDeriv_succ, hP, deriv_mul_r (fun y => P.eval y) (by fun_prop)]
    funext x
    congr 1
    rw [(P.hasDerivAt x).deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

lemma integrable_iteratedDeriv_g (n : ℕ) : Integrable (iteratedDeriv n g) volume := by
  obtain ⟨P, hP⟩ := iteratedDeriv_poly_r n
  have hg : g = fun y => (r y : ℂ) := funext g_eq_ofReal_r
  rw [hg, iteratedDeriv_ofReal, hP]
  exact Integrable.ofReal (integrable_poly_mul_r P)

lemma contDiff_g : ContDiff ℝ (⊤ : ℕ∞) g := by
  rw [show g = fun y => (r y : ℂ) by funext y; exact g_eq_ofReal_r y]
  exact Complex.ofRealCLM.contDiff.comp contDiff_r

lemma fourier_iteratedDeriv_g (n : ℕ) :
    𝓕 (iteratedDeriv n g) = fun x : ℝ => (2 * (π : ℂ) * I * (x : ℂ)) ^ n * g x := by
  have hint : ∀ (m : ℕ), (m : ℕ∞) ≤ (⊤ : ℕ∞) → Integrable (iteratedDeriv m g) volume := by
    intro m _
    exact integrable_iteratedDeriv_g m
  have h := Real.fourier_iteratedDeriv (f := g) (N := (⊤ : ℕ∞)) contDiff_g hint (n := n) (by simp)
  simpa [gauss_self, smul_eq_mul] using h

/-! ## Le vecteur propre `hC`

`hC(x) = π²x²(2πx²−3) e^{-πx²}` vu dans `ℂ`. On prouve `𝓕 hC = hC` (valeur propre 1)
en écrivant `hC = (1/8π) g⁗ + (3/4) g″`, puis en utilisant la linéarité de `𝓕`
et `fourier_iteratedDeriv_g`. -/

/-- `hC(x) = π²x²(2πx²−3) e^{-πx²}`, vu comme nombre complexe. -/
noncomputable def hC (x : ℝ) : ℂ := ((π ^ 2 * x ^ 2 * (2 * π * x ^ 2 - 3) * r x : ℝ) : ℂ)

/-- Linéarité de `𝓕` (addition), au niveau intégral. -/
lemma fourier_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f + g) = 𝓕 f + 𝓕 g := by
  funext w
  simp only [Pi.add_apply]
  rw [Real.fourier_eq (f + g) w, Real.fourier_eq f w, Real.fourier_eq g w]
  rw [← integral_add
    ((Real.fourierIntegral_convergent_iff (f := f) (μ := volume) w).2 hf)
    ((Real.fourierIntegral_convergent_iff (f := g) (μ := volume) w).2 hg)]
  congr 1
  funext v
  rw [Pi.add_apply, smul_add]

/-- Homogénéité de `𝓕` par une constante complexe. -/
lemma fourier_smul_const (c : ℂ) (f : ℝ → ℂ) :
    𝓕 (fun x => c * f x) = fun x => c * 𝓕 f x := by
  funext w
  rw [Real.fourier_eq (fun x => c * f x) w, Real.fourier_eq f w]
  conv_rhs => rw [← smul_eq_mul]
  rw [← MeasureTheory.integral_smul]
  congr 1
  funext v
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-- Puissances de `2πix` : `(2πix)² = -4π²x²`. -/
lemma sq_two_pi_I (x : ℝ) :
    (2 * (π : ℂ) * I * (x : ℂ)) ^ 2 = ((-(4 * (π : ℝ) ^ 2 * x ^ 2) : ℝ) : ℂ) := by
  have h : (2 * (π : ℂ) * I * (x : ℂ)) = ((2 * (π : ℝ) * x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, mul_pow]
  have h2 : (((2 * (π : ℝ) * x : ℝ) : ℂ)) ^ 2 = (((4 * (π : ℝ) ^ 2 * x ^ 2 : ℝ)) : ℂ) := by
    push_cast; ring
  rw [h2, Complex.I_sq]
  push_cast
  ring

/-- Puissances de `2πix` : `(2πix)⁴ = 16π⁴x⁴`. -/
lemma four_two_pi_I (x : ℝ) :
    (2 * (π : ℂ) * I * (x : ℂ)) ^ 4 = ((16 * (π : ℝ) ^ 4 * x ^ 4 : ℝ) : ℂ) := by
  have h : (2 * (π : ℂ) * I * (x : ℂ)) = ((2 * (π : ℝ) * x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, mul_pow]
  have h4 : (((2 * (π : ℝ) * x : ℝ) : ℂ)) ^ 4 = (((16 * (π : ℝ) ^ 4 * x ^ 4 : ℝ)) : ℂ) := by
    push_cast; ring
  have hI4 : (I : ℂ) ^ 4 = 1 := by
    have hI2 : (I : ℂ) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, hI2]
    norm_num
  rw [h4, hI4, mul_one]

/-- Décomposition de `hC` sur `g⁗` et `g″` : `hC = (1/8π) g⁗ + (3/4) g″`. -/
lemma hC_eq_combo :
    hC = (fun x => Complex.ofReal (1 / (8 * π)) * iteratedDeriv 4 g x)
       + (fun x => Complex.ofReal (3 / 4) * iteratedDeriv 2 g x) := by
  funext x
  simp only [Pi.add_apply, hC, iteratedDeriv_four_g, iteratedDeriv_two_g,
    iteratedDeriv_four_r, iteratedDeriv_two_r]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  field_simp
  ring

/-- **Résultat** : `hC` est vecteur propre de `𝓕` pour la valeur propre `1`. -/
theorem fourier_hC_eq_hC : 𝓕 hC = hC := by
  have h4 : Integrable (iteratedDeriv 4 g) := integrable_iteratedDeriv_g 4
  have h2 : Integrable (iteratedDeriv 2 g) := integrable_iteratedDeriv_g 2
  have hA : Integrable (fun x => Complex.ofReal (1 / (8 * π)) * iteratedDeriv 4 g x) :=
    h4.const_mul _
  have hB : Integrable (fun x => Complex.ofReal (3 / 4) * iteratedDeriv 2 g x) :=
    h2.const_mul _
  conv_lhs => rw [hC_eq_combo]
  rw [fourier_add hA hB]
  rw [fourier_smul_const (Complex.ofReal (1 / (8 * π))) (iteratedDeriv 4 g),
      fourier_smul_const (Complex.ofReal (3 / 4)) (iteratedDeriv 2 g)]
  rw [fourier_iteratedDeriv_g 4, fourier_iteratedDeriv_g 2]
  funext x
  simp only [Pi.add_apply, sq_two_pi_I, four_two_pi_I, hC, g_eq_ofReal_r]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  field_simp
  ring

end ScratchP
