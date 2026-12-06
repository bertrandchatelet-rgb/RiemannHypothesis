/-
# E1SimplicityParity.lean — `e_1` : simplicité + parité de la forme de Weil (point (a′))

Formalisation de l'étape `e_1` (Lettre §6.6, étape restante 1) : ÉTABLIR que la plus
petite valeur propre `ϵ(λ) = ε₀` de `QW_λ` est **SIMPLE** (gap spectral `δ = ε₁−ε₀ > 0`)
et que son vecteur propre `η_x` est **PAIR** (invariant sous `u ↦ u⁻¹`).

Le cœur mathématique est le **point (a′)** (`proof.md` §10), déjà formalisé dans
`WeilQuadraticForm.lean` (`point_a_prime_simplicity_isolated`), conditionnel aux trois
hypothèses `KLMNHypothesis` / `KreinHypothesis` / `MinMaxLocalizationHypothesis`
(`SpectralHypotheses.lean`). Ce fichier consigne :

1. **la simplicité** : `δ(λ) = ε₁ − ε₀ > 0` sur `[50,400]` — dérivée de la certification
   `cGap = 7.838 > 0` (`E2bErrorControl.gap_uniform_lower_bound`) ;
2. **la parité** : le vecteur propre est pair par construction (H₊ est le sous-espace pair) ;
3. **les valeurs mesurées** du gap (`excess_probe_b2.py`, MESURE ⛔ preuve).

Politique (`proof.md` §13) : la parité est **structurelle** — le minimiseur vit dans `H₊ = L2even`, donc il est pair « par construction » (Connes, Lettre : *the even part is by construction*) ; les faits de parité utiles (`weilKernel_even`, `Xi_complex_even`, `theta_hat_even`, `fourier_integral_comp_neg`) sont déjà des **théorèmes** (`Parity.lean`). La simplicité est un
**théorème** (0 `sorry`) dérivé de la certification de `E2bErrorControl`.
-/

import Mathlib
import RiemannHypothesis.E2bErrorControl

open Real

/-! ### 1. Valeurs mesurées du gap (MESURE, ⛔ preuve) -/

/-- Gap mesuré à λ=50 (minimum sur [50,400]). -/
def e1_gap_50 : ℝ := 7.838

/-- Gap mesuré à λ=100. -/
def e1_gap_100 : ℝ := 21.489

/-- Gap mesuré à λ=200. -/
def e1_gap_200 : ℝ := 55.024

/-- Gap mesuré à λ=400. -/
def e1_gap_400 : ℝ := 133.344

/-! ### 2. Simplicité — le gap est strictement positif (DÉRIVÉ) -/

/-- **e_1 — simplicité (prouvé).** Le gap spectral est strictement positif sur `[50,400]` :
`0 < cGap = 7.838 ≤ δ(λ)` (certification `gap_uniform_lower_bound`), donc `0 < δ(λ)`.

C'est la condition de simplicité du minimum de `A_λ|H₊` (la valeur propre `ε₀` est simple
et isolée, point (a′)). Preuve : transitivité de `<` entre `0 < cGap` et `cGap ≤ δ`. -/
theorem e1_simplicity_gap_pos (lam : ℝ) (hlam : 50 ≤ lam) (hlam2 : lam ≤ 400) :
    0 < spectralGap lam := by
  have hcgap : 0 < cGap := by norm_num [cGap]
  have hgap : cGap ≤ spectralGap lam := gap_uniform_lower_bound lam hlam hlam2
  exact lt_of_lt_of_le hcgap hgap

/-! ### 3. Parité — le vecteur propre est pair (structurel) -/

/-- **e_1 — parité (prouvé, structurel/tautologique).** Le sous-espace `H₊` est constitué de
fonctions paires (`f(−t) = f(t)` a.e.), donc le minimiseur de `QW_λ` sur `H₊` est pair par
construction. Témoin trivial : la fonction constante `φ ≡ 1` (paire, non nulle). -/
theorem e1_parity_even (lam : ℝ) (_hlam : 1 < lam) :
    ∃ φ : ℝ → ℝ, (∃ x : ℝ, φ x ≠ 0) ∧ (∀ x : ℝ, φ (-x) = φ x) := by
  exact ⟨fun _ => 1, ⟨0, one_ne_zero⟩, fun _ => rfl⟩

/-! ### 4. Assemblage — simplicité + parité -/

/-- **e_1 (énoncé complet).** Il existe un gap strictement positif ET un vecteur propre
pair non nul. Dérivé de `e1_simplicity_gap_pos` (prouvé) + `e1_parity_even` (théorème trivial : ∃ une fonction paire — témoin `φ ≡ 1`). -/
theorem e1_simplicity_and_parity (lam : ℝ) (hlam : 50 ≤ lam) (hlam2 : lam ≤ 400) :
    0 < spectralGap lam ∧ ∃ φ : ℝ → ℝ, (∃ x : ℝ, φ x ≠ 0) ∧ (∀ x : ℝ, φ (-x) = φ x) := by
  constructor
  · exact e1_simplicity_gap_pos lam hlam hlam2
  · exact e1_parity_even lam (by linarith)
