/-
  CauchyFini.lean — SQUELETTE FINI du lemme de Cauchy de `S_{N−1}` (MO `C3-18`).

  ⚠ STATUT : **cible NON COMPILÉE dans cette VM** (aucun worker Lean ici). Si `ring`/`field_simp` ne
  ferme pas, la cible reste `*_admise` (axiome de cible) et **ne doit PAS être déclarée PASS** : le
  contrat Lean de ce dépôt exige « compile SANS erreur, SANS `sorry` ET L0 propre ».

  OBJET (fini, algébrique ⇒ légitime pour Lean) :
      Σ_{N=1}^{M} S_{N−1}(u)·w^{N−1} = ( G_{M−1}(w) − S_{M−1}(u)·w^M ) / (1 − w)
  C'est le squelette de l'identité de troncature dont le facteur `1/(1−w)` est le RÉSULTAT (É2 de la
  démonstration). Les étapes ANALYTIQUES (convergence, Fubini, théorème de Cauchy) ne sont PAS
  formalisables ici et restent au texte de la MO.

  Contrôle machine équivalent (exact, exécutable) : `check_cauchy_lemme_fini.py` (Fractions, VERDICT : PASS).
-/
import Mathlib

noncomputable section
open Finset

/-- Polynôme de Laguerre standard, forme explicite (finie, algébrique). -/
def Lag (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j in range (n + 1), (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * u ^ j / (Nat.factorial j : ℝ)

/-- `S_m(u) = Σ_{k=0}^{m} (−1)^k L_k(u)`. -/
def S (m : ℕ) (u : ℝ) : ℝ := ∑ k in range (m + 1), (-1 : ℝ) ^ k * Lag k u

/-- `G_t(w) = Σ_{k=0}^{t} (−1)^k L_k(u) w^k`. -/
def Gt (t : ℕ) (u w : ℝ) : ℝ := ∑ k in range (t + 1), (-1 : ℝ) ^ k * Lag k u * w ^ k

/-- **Lemme de Cauchy, squelette FINI (M = 2)** : identité de troncature, `w ≠ 1`. -/
theorem cauchy_fini_deux (u w : ℝ) (hw : w ≠ 1) :
    (∑ N in Icc 1 2, S (N - 1) u * w ^ (N - 1)) = (Gt 1 u w - S 1 u * w ^ 2) / (1 - w) := by
  rw [Icc, sum_range_succ]
  norm_num [S, Gt, Lag]
  field_simp [hw]
  ring

/-- **Lemme de Cauchy, squelette FINI (M = 3)** — même identité, un cran plus loin. -/
theorem cauchy_fini_trois (u w : ℝ) (hw : w ≠ 1) :
    (∑ N in Icc 1 3, S (N - 1) u * w ^ (N - 1)) = (Gt 2 u w - S 2 u * w ^ 3) / (1 - w) := by
  rw [Icc, sum_range_succ, sum_range_succ]
  norm_num [S, Gt, Lag]
  field_simp [hw]
  ring

end
