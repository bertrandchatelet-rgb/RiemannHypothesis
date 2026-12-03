/-
# DiagonaliteM.lean — Lemme A : la matrice de Weil est DIAGONALE en base cos

Le fait structurel central : la corrélation symétrisée hors-diagonale s'annule
(`C_sym(j,k,u) = C_{jk}(u) + C_{jk}(2ℓ−u) = 0` pour j ≠ k), par l'imparité du sinus sous la
réflexion `u ↦ 2ℓ−u` : `sin(π·j·(2ℓ−u)/ℓ) = −sin(π·j·u/ℓ)`.

Preuve 0 `sorry`, 0 `axiom` : c'est une identité trigonométrique exacte. Pendant numérique :
`connes/check_e2b_weyl_scale.py` (ρ_diag = 0), `connes/check_e2b_commute_fixe.py` (ρ₁₂ = 2e-16).
-/

import Mathlib

namespace DiagonaliteM

/-- **Identité de réflexion (cœur du Lemme A)** : `sin(π·j·(2ℓ−u)/ℓ) = −sin(π·j·u/ℓ)`. -/
theorem sin_reflection (j : ℕ) (ℓ u : ℝ) (hℓ : ℓ ≠ 0) :
    Real.sin (Real.pi * (j : ℝ) * (2 * ℓ - u) / ℓ) = -Real.sin (Real.pi * (j : ℝ) * u / ℓ) := by
  have harg : Real.pi * (j : ℝ) * (2 * ℓ - u) / ℓ =
      (j : ℝ) * (2 * Real.pi) - Real.pi * (j : ℝ) * u / ℓ := by
    field_simp [hℓ]
  rw [harg, Real.sin_sub]
  have hsin : Real.sin ((j : ℝ) * (2 * Real.pi)) = 0 := by
    simpa using (Real.sin_add_nat_mul_two_pi 0 j)
  have hcos : Real.cos ((j : ℝ) * (2 * Real.pi)) = 1 := Real.cos_nat_mul_two_pi j
  rw [hsin, hcos]
  ring

/-- Forme close de la corrélation hors-diagonale (j ≠ k), coefficient constant en u. -/
noncomputable def corrC (j k : ℕ) (ℓ u : ℝ) : ℝ :=
  -((-1 : ℝ) ^ (j - k)) *
    ((j : ℝ) * Real.sin (Real.pi * (j : ℝ) * u / ℓ) -
      (k : ℝ) * Real.sin (Real.pi * (k : ℝ) * u / ℓ)) /
    (Real.pi * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2))

/-- **Imparité de la corrélation autour du centre** : `C_{jk}(2ℓ−u) = −C_{jk}(u)`. -/
theorem corrC_reflection (j k : ℕ) (ℓ u : ℝ) (hℓ : ℓ ≠ 0) :
    corrC j k ℓ (2 * ℓ - u) = -corrC j k ℓ u := by
  unfold corrC
  rw [sin_reflection j ℓ u hℓ, sin_reflection k ℓ u hℓ]
  ring

/-- **La corrélation symétrisée hors-diagonale s'annule** (Lemme A, version forme close) :
`C_{jk}(u) + C_{jk}(2ℓ−u) = 0`. C'est ce qui rend la matrice de Weil **diagonale**. -/
theorem corrSymm_eq_zero (j k : ℕ) (ℓ u : ℝ) (hℓ : ℓ ≠ 0) :
    corrC j k ℓ u + corrC j k ℓ (2 * ℓ - u) = 0 := by
  rw [corrC_reflection j k ℓ u hℓ]
  ring

end DiagonaliteM
