/-
# Fact62Hermite.lean — la partie « Hermite » de l'Annexe F (Fact 6.2)

Ce fichier formalise la section F.5 de `connes/proof_en_article.md`, qui était
jusqu'ici restée au niveau papier :

* `h_combination` est une combinaison linéaire explicite des deux fonctions de
  Hermite `h₀` et `h₄` (équation (F.16)) ;
* son intégrale sur `ℝ` est nulle (équation (F.17)) ;
* l'unicité : toute combinaison linéaire de `h₀` et `h₄` d'intégrale nulle est
  un multiple scalaire de `h_combination` (fin de F.5).

Conventions. L'annexe F note `hₙ(u) = cₙ Hₙ(√(2π)u) e^{−πu²}`. Le projet définit
`hermiteFunction n x = norm · Hₙ(x) · e^{−x²/2}` ; c'est la même fonction,
composée avec `x = √(2π)u`. On introduit donc `hHermite n u = hermiteFunction n
(√(2π)u)`. Le coefficient `π^(5/4)` qui apparaît ci-dessous vient de ce que les
`hermiteFunction` du projet sont normalisées en `L²` (facteur `π^(−1/4)`),
alors que `h_combination` est écrite dans la normalisation de (5).
-/

import Mathlib
import RiemannHypothesis.Basic

open scoped BigOperators Real
open MeasureTheory

noncomputable section

namespace Fact62Hermite

/-! ## 1. Fonctions de Hermite de l'Annexe F -/

/-- `hₙ(u) = hermiteFunction n (√(2π) u)`, la fonction de Hermite de l'Annexe F. -/
noncomputable def hHermite (n : ℕ) (u : ℝ) : ℝ :=
  hermiteFunction n (Real.sqrt (2 * π) * u)

/-- Le noyau gaussien `H₀(u) = e^{−πu²}`, sans normalisation `L²`. -/
noncomputable def H0 (u : ℝ) : ℝ :=
  Real.exp (-(π : ℝ) * u ^ 2)

/-- Le noyau `H₄(u) = (64π²u⁴ − 96πu² + 12) e^{−πu²}`, sans normalisation `L²`. -/
noncomputable def H4 (u : ℝ) : ℝ :=
  (64 * (π : ℝ) ^ 2 * u ^ 4 - 96 * (π : ℝ) * u ^ 2 + 12) *
    Real.exp (-(π : ℝ) * u ^ 2)

/-- Le polynôme de Hermite `H₄(x) = 16x⁴ − 48x² + 12`. -/
lemma hermitePolynomial_four (x : ℝ) :
    hermitePolynomial 4 x = 16 * x ^ 4 - 48 * x ^ 2 + 12 := by
  simp only [hermitePolynomial]
  ring

/-- `√384 = 8√6`. -/
lemma sqrt_384 : Real.sqrt 384 = 8 * Real.sqrt 6 := by
  rw [show (384 : ℝ) = 64 * 6 by norm_num,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64)]
  rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]

/-- Forme explicite de `h₀(√(2π)u) = π^(−1/4) e^{−πu²}`. -/
lemma hHermite_zero_eq (u : ℝ) :
    hHermite 0 u = (π : ℝ) ^ (-1 / 4 : ℝ) * H0 u := by
  have hsq : (Real.sqrt (2 * π)) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-((Real.sqrt (2 * π) * u) ^ 2) / 2) = Real.exp (-(π : ℝ) * u ^ 2) := by
    rw [mul_pow, hsq]
    ring_nf
  simp only [hHermite, hermiteFunction]
  rw [hermitePolynomial.eq_1]
  rw [show ((Nat.factorial 0 : ℕ) : ℝ) = 1 by norm_num]
  rw [show ((2 : ℝ) ^ (0 : ℕ)) = 1 by norm_num]
  simp only [mul_one, Real.sqrt_one, div_one, hexp, H0]

/-- Forme explicite de `h₄(√(2π)u)`. -/
lemma hHermite_four_eq (u : ℝ) :
    hHermite 4 u = (π : ℝ) ^ (-1 / 4 : ℝ) / (8 * Real.sqrt 6) * H4 u := by
  have hX2 : (Real.sqrt (2 * π) * u) ^ 2 = 2 * (π : ℝ) * u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)]
  have hX4 : (Real.sqrt (2 * π) * u) ^ 4 = 4 * (π : ℝ) ^ 2 * u ^ 4 := by
    rw [show (Real.sqrt (2 * π) * u) ^ 4 = ((Real.sqrt (2 * π) * u) ^ 2) ^ 2 by ring,
      hX2]
    ring
  have hexp : Real.exp (-((Real.sqrt (2 * π) * u) ^ 2) / 2) = Real.exp (-(π : ℝ) * u ^ 2) := by
    rw [hX2]
    ring_nf
  simp only [hHermite, hermiteFunction]
  rw [hermitePolynomial_four]
  rw [show ((2 : ℝ) ^ (4 : ℕ)) = 16 by norm_num]
  rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num]
  rw [show (16 * 24 : ℝ) = 384 by norm_num]
  rw [sqrt_384]
  rw [hexp, hX4, hX2]
  unfold H4
  ring

/-- **Équation (F.16), forme polynomiale.** `h` est `π/32` fois `H₄` moins
`3π/8` fois `H₀`. -/
lemma h_combination_eq_poly (u : ℝ) :
    h_combination u = (π : ℝ) / 32 * H4 u - (3 * (π : ℝ) / 8) * H0 u := by
  unfold h_combination H4 H0
  ring

/-- **Équation (F.16).** `h_combination` est une combinaison linéaire explicite
de `h₀` et `h₄` : `h = (π^(5/4)√6/4)·h₄ − (3π^(5/4)/8)·h₀`. -/
theorem h_combination_eq (u : ℝ) :
    h_combination u =
      ((π : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt 6 / 4) * hHermite 4 u -
        (3 * (π : ℝ) ^ (5 / 4 : ℝ) / 8) * hHermite 0 u := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  have hpow : (π : ℝ) ^ (5 / 4 : ℝ) * (π : ℝ) ^ (-1 / 4 : ℝ) = π := by
    rw [← Real.rpow_add hπ]
    norm_num
  have hc4 :
      ((π : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt 6 / 4) *
          ((π : ℝ) ^ (-1 / 4 : ℝ) / (8 * Real.sqrt 6)) = (π : ℝ) / 32 := by
    field_simp
    rw [← Real.rpow_add hπ]
    norm_num
    ring
  have hc0 :
      (3 * (π : ℝ) ^ (5 / 4 : ℝ) / 8) * (π : ℝ) ^ (-1 / 4 : ℝ) =
        (3 * (π : ℝ) / 8) := by
    rw [show (3 * (π : ℝ) ^ (5 / 4 : ℝ) / 8) * (π : ℝ) ^ (-1 / 4 : ℝ) =
      3 * ((π : ℝ) ^ (5 / 4 : ℝ) * (π : ℝ) ^ (-1 / 4 : ℝ)) / 8 by ring]
    rw [hpow]
  calc
    h_combination u = (π : ℝ) / 32 * H4 u - (3 * (π : ℝ) / 8) * H0 u :=
      h_combination_eq_poly u
    _ = ((π : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt 6 / 4) *
          ((π : ℝ) ^ (-1 / 4 : ℝ) / (8 * Real.sqrt 6) * H4 u) -
        (3 * (π : ℝ) ^ (5 / 4 : ℝ) / 8) * ((π : ℝ) ^ (-1 / 4 : ℝ) * H0 u) := by
      rw [← hc4, ← hc0]
      ring
    _ = ((π : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt 6 / 4) * hHermite 4 u -
        (3 * (π : ℝ) ^ (5 / 4 : ℝ) / 8) * hHermite 0 u := by
      rw [hHermite_four_eq, hHermite_zero_eq]

/-! ## 2. Intégrales gaussiennes (F.17) -/

/-- `∫₀^∞ xⁿ e^{−πx²} dx = π^{−(n+1)/2} (1/2) Γ((n+1)/2)` (formule Gamma). -/
lemma integral_pow_exp_neg_pi_sq_Ioi (n : ℕ) :
    (∫ x in Set.Ioi 0, x ^ n * Real.exp (-(π : ℝ) * x ^ 2)) =
      (π : ℝ) ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ)) (b := π)
    (by norm_num) (by have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith) Real.pi_pos
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  exact h

/-- `Γ(3/2) = √π/2`. -/
lemma Gamma_three_div_two : Real.Gamma (3 / 2 : ℝ) = Real.sqrt π / 2 := by
  have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
  rw [h, Real.Gamma_one_half_eq]
  ring

/-- `Γ(5/2) = 3√π/4`. -/
lemma Gamma_five_div_two : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt π / 4 := by
  have h := Real.Gamma_add_one (s := (3 / 2 : ℝ)) (by norm_num)
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h
  rw [h, Gamma_three_div_two]
  ring

/-- `∫₀^∞ x² e^{−πx²} dx = 1/(4π)`. -/
lemma integral_sq_exp_neg_pi_sq_Ioi :
    (∫ x in Set.Ioi 0, x ^ 2 * Real.exp (-(π : ℝ) * x ^ 2)) = 1 / (4 * π) := by
  have h := integral_pow_exp_neg_pi_sq_Ioi 2
  rw [h]
  norm_num
  rw [Gamma_three_div_two, Real.sqrt_eq_rpow]
  ring_nf
  have hπ : (0 : ℝ) < π := Real.pi_pos
  rw [← Real.rpow_add hπ]
  norm_num
  rw [Real.rpow_neg_one]

/-- `∫₀^∞ x⁴ e^{−πx²} dx = 3/(8π²)`. -/
lemma integral_quartic_exp_neg_pi_sq_Ioi :
    (∫ x in Set.Ioi 0, x ^ 4 * Real.exp (-(π : ℝ) * x ^ 2)) = 3 / (8 * π ^ 2) := by
  have h := integral_pow_exp_neg_pi_sq_Ioi 4
  rw [h]
  norm_num
  rw [Gamma_five_div_two, Real.sqrt_eq_rpow]
  ring_nf
  have hπ : (0 : ℝ) < π := Real.pi_pos
  rw [← Real.rpow_add hπ]
  norm_num

/-- Intégrabilité de `x² e^{−πx²}`. -/
lemma integrable_sq_exp_neg_pi_sq :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(π : ℝ) * x ^ 2)) := by
  simpa [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (b := (π : ℝ)) Real.pi_pos (s := (2 : ℝ)) (by norm_num)

/-- Intégrabilité de `x⁴ e^{−πx²}`. -/
lemma integrable_quartic_exp_neg_pi_sq :
    Integrable (fun x : ℝ => x ^ 4 * Real.exp (-(π : ℝ) * x ^ 2)) := by
  simpa [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (b := (π : ℝ)) Real.pi_pos (s := (4 : ℝ)) (by norm_num)

/-- `∫_ℝ e^{−πx²} dx = 1`. -/
lemma integral_exp_neg_pi_sq :
    (∫ x : ℝ, Real.exp (-(π : ℝ) * x ^ 2)) = 1 := by
  rw [integral_gaussian (π : ℝ), div_self Real.pi_ne_zero, Real.sqrt_one]

/-- `∫_ℝ x² e^{−πx²} dx = 1/(2π)`. -/
lemma integral_sq_exp_neg_pi_sq :
    (∫ x : ℝ, x ^ 2 * Real.exp (-(π : ℝ) * x ^ 2)) = 1 / (2 * π) := by
  have hIoi := integral_sq_exp_neg_pi_sq_Ioi
  have h := integral_comp_abs (f := fun x : ℝ => x ^ 2 * Real.exp (-(π : ℝ) * x ^ 2))
  have hleft : (∫ x : ℝ, x ^ 2 * Real.exp (-(π : ℝ) * x ^ 2)) =
      ∫ x : ℝ, (fun y : ℝ => y ^ 2 * Real.exp (-(π : ℝ) * y ^ 2)) |x| := by
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only
    rw [sq_abs]
  rw [hleft, h, hIoi]
  field_simp
  ring

/-- `∫_ℝ x⁴ e^{−πx²} dx = 3/(4π²)`. -/
lemma integral_quartic_exp_neg_pi_sq :
    (∫ x : ℝ, x ^ 4 * Real.exp (-(π : ℝ) * x ^ 2)) = 3 / (4 * π ^ 2) := by
  have hIoi := integral_quartic_exp_neg_pi_sq_Ioi
  have h := integral_comp_abs (f := fun x : ℝ => x ^ 4 * Real.exp (-(π : ℝ) * x ^ 2))
  have hleft : (∫ x : ℝ, x ^ 4 * Real.exp (-(π : ℝ) * x ^ 2)) =
      ∫ x : ℝ, (fun y : ℝ => y ^ 4 * Real.exp (-(π : ℝ) * y ^ 2)) |x| := by
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only
    have h4abs : |x| ^ 4 = x ^ 4 := by
      rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
      ring
    rw [h4abs, sq_abs]
  rw [hleft, h, hIoi]
  field_simp
  ring

/-- **Équation (F.17).** `∫_ℝ h = 0`. -/
theorem integral_h_combination : (∫ u : ℝ, h_combination u) = 0 := by
  have h2 := integral_sq_exp_neg_pi_sq
  have h4 := integral_quartic_exp_neg_pi_sq
  have h2i := integrable_sq_exp_neg_pi_sq
  have h4i := integrable_quartic_exp_neg_pi_sq
  rw [show (fun u : ℝ => h_combination u) =
      (fun u : ℝ =>
        (2 * (π : ℝ) ^ 3) * (u ^ 4 * Real.exp (-(π : ℝ) * u ^ 2)) -
          (3 * (π : ℝ) ^ 2) * (u ^ 2 * Real.exp (-(π : ℝ) * u ^ 2))) by
    funext u
    unfold h_combination
    ring]
  rw [integral_sub (h4i.const_mul _) (h2i.const_mul _), integral_const_mul,
    integral_const_mul, h4, h2]
  field_simp
  ring

/-! ## 3. Intégrabilité et unicité dans le plan de Hermite (fin de F.5) -/

/-- Intégrabilité de `e^{−πu²}`. -/
lemma integrable_exp_neg_pi_sq :
    Integrable (fun u : ℝ => Real.exp (-(π : ℝ) * u ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (b := (π : ℝ)) Real.pi_pos

/-- Intégrabilité de `H₀`. -/
lemma integrable_H0 : Integrable (fun u : ℝ => H0 u) := by
  unfold H0
  exact integrable_exp_neg_pi_sq

/-- Intégrabilité de `H₄`. -/
lemma integrable_H4 : Integrable (fun u : ℝ => H4 u) := by
  have h4i := integrable_quartic_exp_neg_pi_sq
  have h2i := integrable_sq_exp_neg_pi_sq
  have h0i := integrable_exp_neg_pi_sq
  rw [show (fun u : ℝ => H4 u) =
      fun u => 64 * (π : ℝ) ^ 2 * (u ^ 4 * Real.exp (-(π : ℝ) * u ^ 2)) -
        96 * (π : ℝ) * (u ^ 2 * Real.exp (-(π : ℝ) * u ^ 2)) +
          12 * Real.exp (-(π : ℝ) * u ^ 2) by
    funext u
    unfold H4
    ring]
  exact ((h4i.const_mul _).sub (h2i.const_mul _)).add (h0i.const_mul _)

/-- Intégrabilité de `h₀`. -/
lemma integrable_hHermite_zero : Integrable (fun u : ℝ => hHermite 0 u) := by
  rw [show (fun u : ℝ => hHermite 0 u) =
      fun u => (π : ℝ) ^ (-1 / 4 : ℝ) * H0 u by
    funext u
    rw [hHermite_zero_eq]]
  exact integrable_H0.const_mul _

/-- Intégrabilité de `h₄`. -/
lemma integrable_hHermite_four : Integrable (fun u : ℝ => hHermite 4 u) := by
  rw [show (fun u : ℝ => hHermite 4 u) =
      fun u => (π : ℝ) ^ (-1 / 4 : ℝ) / (8 * Real.sqrt 6) * H4 u by
    funext u
    rw [hHermite_four_eq]]
  exact integrable_H4.const_mul _

/-- `∫_ℝ h₀ = π^(−1/4)`. -/
lemma integral_hHermite_zero :
    (∫ u : ℝ, hHermite 0 u) = (π : ℝ) ^ (-1 / 4 : ℝ) := by
  rw [show (fun u : ℝ => hHermite 0 u) =
      fun u => (π : ℝ) ^ (-1 / 4 : ℝ) * H0 u by
    funext u
    rw [hHermite_zero_eq]]
  rw [integral_const_mul]
  have h : (∫ u : ℝ, H0 u) = 1 := by
    unfold H0
    exact integral_exp_neg_pi_sq
  rw [h, mul_one]

/-- **Fin de F.5 (unicité).** Toute combinaison linéaire de `h₀` et `h₄`
d'intégrale nulle est un multiple scalaire de `h_combination`. -/
theorem eq_smul_h_combination_of_integral_eq_zero
    (a b : ℝ) (h : (∫ u : ℝ, a * hHermite 0 u + b * hHermite 4 u) = 0) :
    ∃ c : ℝ, ∀ u : ℝ, a * hHermite 0 u + b * hHermite 4 u = c * h_combination u := by
  set A : ℝ := (π : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt 6 / 4 with hAdef
  set B : ℝ := 3 * (π : ℝ) ^ (5 / 4 : ℝ) / 8 with hBdef
  have hA : A ≠ 0 := by
    rw [hAdef]
    positivity
  have hcomb : ∀ u : ℝ, h_combination u = A * hHermite 4 u - B * hHermite 0 u := by
    intro u
    rw [h_combination_eq, ← hAdef, ← hBdef]
  set L0 : ℝ := ∫ u : ℝ, hHermite 0 u with hL0def
  set L4 : ℝ := ∫ u : ℝ, hHermite 4 u with hL4def
  have hi0 : Integrable (fun u : ℝ => hHermite 0 u) := integrable_hHermite_zero
  have hi4 : Integrable (fun u : ℝ => hHermite 4 u) := integrable_hHermite_four
  have hL0 : L0 ≠ 0 := by
    rw [hL0def, integral_hHermite_zero]
    positivity
  -- `∫ h_combination = A ∫ h₄ − B ∫ h₀ = 0`
  have hcombInt : A * L4 - B * L0 = 0 := by
    have hc : (∫ u : ℝ, h_combination u) = 0 := integral_h_combination
    rw [show (fun u : ℝ => h_combination u) =
        fun u => A * hHermite 4 u - B * hHermite 0 u by
      funext u
      exact hcomb u] at hc
    rw [integral_sub (hi4.const_mul A) (hi0.const_mul B), integral_const_mul,
      integral_const_mul] at hc
    rwa [← hL0def, ← hL4def] at hc
  -- `a ∫ h₀ + b ∫ h₄ = 0`
  have hsum : a * L0 + b * L4 = 0 := by
    have hc := h
    rw [integral_add (hi0.const_mul a) (hi4.const_mul b), integral_const_mul,
      integral_const_mul] at hc
    rwa [← hL0def, ← hL4def] at hc
  have hL4eq : A * L4 = B * L0 := by linarith
  -- le système linéaire en `(a, b)` est de rang 1
  have ha : A * a + B * b = 0 := by
    have hmul : A * (a * L0 + b * L4) = 0 := by rw [hsum, mul_zero]
    have key : A * (a * L0 + b * L4) = L0 * (A * a + B * b) := by
      calc
        A * (a * L0 + b * L4) = A * a * L0 + b * (A * L4) := by ring
        _ = A * a * L0 + b * (B * L0) := by rw [hL4eq]
        _ = L0 * (A * a + B * b) := by ring
    rw [key] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hL0
  have haA : a = -(b * B) / A := by
    rw [eq_div_iff hA]
    linarith
  refine ⟨b / A, fun u => ?_⟩
  rw [hcomb u, haA]
  field_simp
  ring

end Fact62Hermite


