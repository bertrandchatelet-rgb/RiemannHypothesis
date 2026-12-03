/-
# SpectralTheory.lean — Vocabulaire spectral (valeur propre, gap, simplicité)

Brique minimale de théorie spectrale, prouvée SANS `sorry` : la notion de valeur
propre et les lemmes structurels (gap positif, minorante, transfert). La théorie
SPECTRALE PROFONDE (Gantmacher–Krein, Krein, prolate) reste hors mathlib et sera
importée ultérieurement (axiomes dédiés).
-/

import Mathlib

/-- μ est valeur propre de l'opérateur `A` : il existe un vecteur propre non nul
    `f` tel que `A f = μ • f`. -/
def IsEigenvalue {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E → E) (μ : ℝ) : Prop :=
  ∃ f : E, f ≠ 0 ∧ A f = μ • f

/-- Le gap spectral μ₁ − μ₀ est strictement positif dès que μ₀ < μ₁. -/
theorem spectral_gap_pos {μ0 μ1 : ℝ} (hgap : μ0 < μ1) : 0 < μ1 - μ0 :=
  sub_pos_of_lt hgap

/-- Deux valeurs propres ordonnées μ₀ < μ₁ < μ₂ sont deux à deux distinctes. -/
theorem distinct_eigenvalues_of_order {μ0 μ1 μ2 : ℝ} (h01 : μ0 < μ1) (h12 : μ1 < μ2) :
    μ0 ≠ μ1 ∧ μ1 ≠ μ2 ∧ μ0 ≠ μ2 := by
  constructor
  · exact ne_of_lt h01
  constructor
  · exact ne_of_lt h12
  · exact ne_of_lt (lt_trans h01 h12)

/-- Le transfert : si le gap `g` est minoré par une constante strictement positive
    `c₀`, alors `g` est strictement positif. -/
theorem transfer_gap_pos {g c₀ : ℝ} (hc0 : 0 < c₀) (hgap : c₀ ≤ g) : 0 < g := by
  linarith

/-- Si le gap est minoré par `c₀ > 0` et que `μ₀ < μ₁`, alors `μ₁ − μ₀ ≥ c₀ > 0`. -/
theorem gap_minorant_pos {μ0 μ1 c₀ : ℝ} (hgap : μ0 < μ1) (_hc0 : 0 < c₀)
    (_hmin : c₀ ≤ μ1 - μ0) : 0 < μ1 - μ0 := by
  linarith

/-- L'opérateur nul a 0 pour valeur propre (témoin : toute fonction constante non nulle). -/
theorem zero_operator_has_eigenvalue_zero : IsEigenvalue (fun _ : ℝ → ℝ => 0) 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h
    have h0 : (fun _ : ℝ => (1 : ℝ)) 0 = (fun _ : ℝ => (0 : ℝ)) 0 := congr_fun h 0
    norm_num at h0
  · funext x
    simp

/-- L'opérateur identité a 1 pour valeur propre. -/
theorem identity_has_eigenvalue_one : IsEigenvalue (fun f : ℝ → ℝ => f) 1 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h
    have h0 : (fun _ : ℝ => (1 : ℝ)) 0 = (fun _ : ℝ => (0 : ℝ)) 0 := congr_fun h 0
    norm_num at h0
  · funext x
    simp
