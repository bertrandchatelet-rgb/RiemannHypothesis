/-
# Theorem61Refine.lean — raffinement du passage à la limite (factorisation)

L'ancien axiome `theorem61_galerkin_passage` (`Theorem61.lean` ; désormais fusionné dans `weil_toeplitz_hypotheses`, `E3Convergence.lean`) regroupait *tout* le passage à
la limite, y compris « les troncatures `ηseq` ont leurs zéros réels ». Or cette dernière partie
**n'a pas besoin d'être un axiome** : elle se **dérive** du résultat fini
`finite_truncation_real_zeros_chain` (`Interlacing.lean`), dès que chaque `ηseq n` est le polynôme
de Fourier d'un vecteur **pair** à terme constant non nul.

Ce fichier fournit cette dérivation (théorème, 0 `sorry`) : c'est la **factorisation honnête** de
l'ancien axiome `theorem61_galerkin_passage` — seules restent en axiomes la *convergence spectrale* +
Weierstrass/Morera + Paley–Wiener.
-/

import Mathlib
import RiemannHypothesis.Interlacing

open Real
open Complex
open Matrix

/-! ### La factorisation : zéros réels des troncatures DÉRIVÉS du résultat fini -/

/-- **Théorème (PROUVÉ — 0 `sorry`).** Si chaque `ηseq n` est le polynôme de Fourier d'un vecteur
    pair `vseq n` à terme constant non nul, alors chaque `ηseq n` a tous ses zéros réels — par le
    résultat fini `finite_truncation_real_zeros_chain` (conditionnel aux 2 axiomes profonds Cohn +
    interlacing de Toeplitz). Ceci factorise la partie « zéros réels » de l'ancien `theorem61_galerkin_passage` :
    elle n'est plus un axiome. -/
theorem truncations_real_zeros
    (ηseq : ℕ → ℂ → ℂ)
    (vseq : (n : ℕ) → Fin (n + 1) → ℝ)
    (h_fourier : ∀ (n : ℕ) (z : ℂ),
      ηseq n z = ∑ k : Fin (n + 1),
        (vseq n k : ℂ) *
          Complex.exp (Complex.ofReal (2 * Real.pi * (k.val : ℝ)) * Complex.I * z))
    (h_even : ∀ n, antiDiagFlip (n + 1) *ᵥ vseq n = vseq n)
    (h_ne_zero : ∀ n, (vseq n 0 : ℂ) ≠ 0) :
    ∀ n, ∀ z : ℂ, ηseq n z = 0 → z.im = 0 := by
  intro n z hz
  apply finite_truncation_real_zeros_chain n (vseq n) (h_even n) (h_ne_zero n) z
  rw [h_fourier n z] at hz
  exact hz
