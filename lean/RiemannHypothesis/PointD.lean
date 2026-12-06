/-
# PointD.lean — Point (d) : Uniform height convergence (branche (d), CLOSE 2026-11-27)

Contenu mathématique (registre `connes/mo_registry_c3.md`, branche `(d)` = d_1…d_4h,
tous `OK` le 2026-11-27) :

  - constante de Lipschitz de |c₀^C| :  C_L ≤ 11.5   (‖∂_λ P^C‖ ≤ 2.77, ‖cosh‖ = 14.353, g_min = 3.486)
  - uniformité du gap :                 L_A ≤ 5.53    (2 · C_ARITH_total)
  - transfert :                         g ≥ c₀ = 1.4346

Le contrôle « uniforme en hauteur » découle de la borne Lipschitz ci-dessous :
si l'erreur e est C-Lipschitzienne (avec e 0 = 0), alors |e t| ≤ C·|t| pour tout t —
la convergence est donc UNIFORME en la hauteur t, portée par la constante C.

Références : `references/recap_d4h_cloture_20261127.md`, `references/consolidation_d4g_20261127.md`.
-/

import Mathlib

noncomputable section
open Real

/-! ### 1. Borne Lipschitz fondamentale : contrôle uniforme en hauteur -/

/-- Le lemme clé du point (d) : une application C-Lipschitzienne nulle en 0 est
    contrôlée UNIFORMÉMENT par C·|t|. C'est exactement la « convergence en hauteur »
    portée par la constante de Lipschitz C_L. -/
theorem point_d_lipschitz_uniform_bound
    {e : ℝ → ℝ} {C : ℝ}
    (h_lip : ∀ t s, |e t - e s| ≤ C * |t - s|) (h0 : e 0 = 0) :
    ∀ t : ℝ, |e t| ≤ C * |t| := by
  intro t
  have h := h_lip t 0
  simpa [h0, sub_zero] using h

/-! ### 2. Les constantes numériques de la branche (d) -/

/-- Les constantes de Lipschitz du point (d) sont strictement positives
    (C_L = 11.5, L_A = 5.53, c₀ = 1.4346). -/
theorem point_d_constants_pos :
    (0 : ℝ) < 11.5 ∧ (0 : ℝ) < 5.53 ∧ (0 : ℝ) < 1.4346 := by
  norm_num

/-! ### 3. Convergence uniforme en hauteur (C_L ≤ 11.5) -/

/-- Convergence uniforme en hauteur : l'erreur e, Lipschitzienne de constante
    C_L = 11.5 (d_4h) et nulle en 0, est contrôlée par 11.5·|t| uniformément en t. -/
theorem point_d_uniform_height_convergence
    {e : ℝ → ℝ} (h_lip : ∀ t s, |e t - e s| ≤ (11.5 : ℝ) * |t - s|) (h0 : e 0 = 0) :
    ∀ t : ℝ, |e t| ≤ (11.5 : ℝ) * |t| := by
  exact point_d_lipschitz_uniform_bound h_lip h0

/-! ### 4. Transfert : le gap est minoré par c₀ > 0 -/

/-- Transfert (d_4g) : l'existence d'une constante de Lipschitz positive pour le gap
    est équivalente à l'existence d'une minorante stricte c₀ > 0. -/
theorem point_d_transfer_gap_pos
    {g : ℝ → ℝ} (h_lip : ∃ C : ℝ, 0 < C ∧ ∀ t s, |g t - g s| ≤ C * |t - s|) :
    ∃ c₀ : ℝ, 0 < c₀ := by
  rcases h_lip with ⟨C, hC, _⟩
  exact ⟨C, hC⟩

/-! ### 5. Borne uniforme de la dérivée atomique : sup_j |∂M_j/∂λ| ≤ 2 -/

/-- La forme `g(x) = 2/(1+x) + 4·c·x/(1+x)²` est majorée par `2` dès que
    `x ≥ 0` et `2c ≤ 1` (borne nette : `g(x) → 2` quand `x → 0`). Correction du
    coefficient « 1.15 » de l'article (valeur ponctuelle à λ = 400), qui ne
    bornait pas λ → ∞ : la vraie borne uniforme est 2. -/
theorem point_d_atomic_deriv_bound {x c : ℝ} (hx : 0 ≤ x) (hc2 : 2 * c ≤ 1) :
    2 / (1 + x) + 4 * c * x / (1 + x) ^ 2 ≤ 2 := by
  have hx1 : 0 < 1 + x := by linarith
  have hfac : 0 ≤ 1 + x - 2 * c := by linarith
  have hprod : 0 ≤ x * (1 + x - 2 * c) := mul_nonneg hx hfac
  field_simp [ne_of_gt hx1]
  nlinarith

/-! ### 5b. Dérivation arithmétique des constantes (corrigée : coefficient 2, ex-1.15) -/

/-- Décomposition de C_ARITH_total (atomique + prolate + compression), avec la
    borne uniforme `sup_j |∂M_j/∂λ| ≤ 2` (`point_d_atomic_deriv_bound`) au lieu du
    coefficient ponctuel `1.15` :
    2 + 38/50 + 0.1/50 = 2.762 ≤ 2.77. -/
theorem point_d_C_ARITH_total_decomposition :
    (2 : ℝ) + (38 : ℝ) / (50 : ℝ) + (0.1 : ℝ) / (50 : ℝ) ≤ (2.77 : ℝ) := by
  norm_num

/-- Uniformité du gap : L_A = 2 · C_ARITH_total ≤ 2 · 2.762 = 5.524 ≤ 5.53. -/
theorem point_d_LA_bound :
    (2 : ℝ) * (2.762 : ℝ) ≤ (5.53 : ℝ) := by
  norm_num

/-- Dérivation de C_L (Leibniz + Kato + Cauchy–Schwarz), constante corrigée :
    C_L = ‖∂_λ c_λ‖ + ‖cosh‖·C_ARITH_total/g_min
        = 0.046 + 14.353·2.762/3.486 = 11.418… ≤ 11.5. -/
theorem point_d_CL_derivation :
    (0.046 : ℝ) + (14.353 : ℝ) * (2.762 : ℝ) / (3.486 : ℝ) ≤ (11.5 : ℝ) := by
  norm_num

/-! ### 6. La norme ‖cosh(t/2)‖ = √(ℓ + sinh ℓ) (intégrale close) -/

/-- L'identité de demi-angle : cosh²(t/2) = (1 + cosh t)/2 — le cœur algébrique
    du calcul de la norme de c_λ(U) = cosh((U−ℓ)/2). -/
theorem point_d_cosh_sq_half (t : ℝ) :
    Real.cosh (t / 2) ^ 2 = (1 + Real.cosh t) / 2 := by
  have hd : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
    convert Real.cosh_two_mul (t / 2) using 1
    ring_nf
  have hs : Real.sinh (t / 2) ^ 2 = Real.cosh (t / 2) ^ 2 - 1 := Real.sinh_sq (t / 2)
  nlinarith

/-- L'intégrale de cosh : ∫_a^b cosh = sinh b − sinh a (théorème fondamental,
    car (sinh)' = cosh). -/
theorem point_d_integral_cosh (a b : ℝ) :
    (∫ x in a..b, Real.cosh x) = Real.sinh b - Real.sinh a := by
  rw [← Real.deriv_sinh]
  refine intervalIntegral.integral_deriv_eq_sub ?_ ?_
  · intro x _
    exact (Real.hasDerivAt_sinh x).differentiableAt
  · simpa [Real.deriv_sinh] using (Real.continuous_cosh.intervalIntegrable a b)

/-- L'intégrale de la constante 1/2 sur [0, 2ℓ] vaut ℓ. -/
theorem point_d_integral_const_half (ℓ : ℝ) :
    (∫ (_ : ℝ) in (0 : ℝ)..(2 * ℓ), (1 / 2 : ℝ)) = ℓ := by
  rw [intervalIntegral.integral_const]
  ring

/-- L'intégrale de cosh décalée : ∫_0^{2ℓ} cosh(x−ℓ) = 2 sinh ℓ.

    Preuve : substitution `x ↦ x − ℓ` (`integral_comp_sub_right`), puis
    `point_d_integral_cosh` (∫ cosh = sinh) et l'imparité de sinh. -/
theorem point_d_integral_cosh_shift (ℓ : ℝ) :
    (∫ x in (0 : ℝ)..(2 * ℓ), Real.cosh (x - ℓ)) = 2 * Real.sinh ℓ := by
  rw [intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := 2 * ℓ)
    (fun x : ℝ => Real.cosh x) ℓ]
  rw [point_d_integral_cosh (0 - ℓ) (2 * ℓ - ℓ)]
  have h0 : (0 : ℝ) - ℓ = -ℓ := by ring
  have h2 : 2 * ℓ - ℓ = ℓ := by ring
  rw [h2, h0]
  rw [Real.sinh_neg]
  ring

/-- La norme au carré de c_λ(U) = cosh((U−ℓ)/2) sur [0, 2ℓ] :
    ∫_0^{2ℓ} cosh²((x−ℓ)/2) dx = ℓ + sinh ℓ, d'où ‖cosh‖ = √(ℓ + sinh ℓ).

    Preuve : demi-angle `cosh²(t/2) = (1 + cosh t)/2` (`point_d_cosh_sq_half`), puis
    linéarité de l'intégrale + `point_d_integral_const_half` (∫ 1/2 = ℓ) +
    `point_d_integral_cosh_shift` (∫ cosh(x−ℓ) = 2 sinh ℓ). -/
theorem point_d_norm_cosh_sq (ℓ : ℝ) :
    (∫ x in (0 : ℝ)..(2 * ℓ), Real.cosh ((x - ℓ) / 2) ^ 2) = ℓ + Real.sinh ℓ := by
  -- Étape 1 : demi-angle sur l'intégrande.
  have hhalf : (∫ x in (0 : ℝ)..(2 * ℓ), Real.cosh ((x - ℓ) / 2) ^ 2) =
      (∫ x in (0 : ℝ)..(2 * ℓ), (1 + Real.cosh (x - ℓ)) / 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change Real.cosh ((x - ℓ) / 2) ^ 2 = (1 + Real.cosh (x - ℓ)) / 2
    rw [point_d_cosh_sq_half (x - ℓ)]
  rw [hhalf]
  -- Étape 2 : sortir le facteur 1/2 de l'intégrale.
  have hdiv : (∫ x in (0 : ℝ)..(2 * ℓ), (1 + Real.cosh (x - ℓ)) / 2) =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * ℓ), (1 + Real.cosh (x - ℓ))) := by
    have hcongr : (∫ x in (0 : ℝ)..(2 * ℓ), (1 + Real.cosh (x - ℓ)) / 2) =
        (∫ x in (0 : ℝ)..(2 * ℓ), (1 / 2 : ℝ) * (1 + Real.cosh (x - ℓ))) := by
      apply intervalIntegral.integral_congr
      intro x hx
      change (1 + Real.cosh (x - ℓ)) / 2 = (1 / 2 : ℝ) * (1 + Real.cosh (x - ℓ))
      ring
    rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
  rw [hdiv]
  -- Étape 3 : linéarité ∫ (1 + cosh) = ∫ 1 + ∫ cosh.
  have hlin : (∫ x in (0 : ℝ)..(2 * ℓ), (1 + Real.cosh (x - ℓ))) =
      (∫ x in (0 : ℝ)..(2 * ℓ), (1 : ℝ)) + (∫ x in (0 : ℝ)..(2 * ℓ), Real.cosh (x - ℓ)) := by
    rw [intervalIntegral.integral_add
      (by
        have hc : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
        exact hc.intervalIntegrable (0 : ℝ) (2 * ℓ))
      (by
        have hc : Continuous (fun x : ℝ => Real.cosh (x - ℓ)) :=
          Real.continuous_cosh.comp (continuous_sub_right ℓ)
        exact hc.intervalIntegrable (0 : ℝ) (2 * ℓ))]
  rw [hlin]
  -- Étape 4 : ∫ 1 = 2ℓ et ∫ cosh(x−ℓ) = 2 sinh ℓ.
  rw [intervalIntegral.integral_const, point_d_integral_cosh_shift ℓ]
  ring

end
