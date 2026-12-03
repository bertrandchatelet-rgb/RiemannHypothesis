/-
# BandEdgeChoice.lean — Étape 4 : le choix de bord de bande `c = c(lam, β)` (prérequis 1)

Formalisation de l'Étape 4 du plan de détermination de la relation `c = c(lam, α)` :

- le **bord de bande** `n*(c) = 2c/π` (Slepian) ;
- le **profil logistique** de Landau–Widom (1980) : `lam_n(c) = (1 + e^{π(n − 2c/π)})^{−1}`,
  donc `1 − lam_n(c) = (1 + e^{−π(n − 2c/π)})^{−1}` ;
- le **choix de bord de bande** `c = (π/2)·n − (β/2)·log lam`, qui réalise exactement
  `π(n − 2c/π) = β·log lam` ;
- la conséquence : `1 − lam_n(c) = (1 + lam^{−β})^{−1}`.

Ici `β` est l'**exposant** (la « subtilité d'exposant » de `proof.md` §8.2 quater).
⚠️ **Signe** : `bandEdgeChoice_position` réalise `π(n − 2c/π) = β·log lam` **sans** signe `−` ;
pour un gap **petit** (`1 − lam_n ≪ 1`), `n` doit être **sous** le bord de bande, donc `β` **négatif**.
**Exposant tranché** : le terme C₂ de la chaîne §8.2 bis est `(1 − lam_N)^{1/2}` ; pour
`(1 − lam_N)^{1/2} ≈ lam^{−1/2−α}`, il faut `1 − lam_N ≈ lam^{−1−2α}`, donc **`β = −(1 + 2α)`**
(magnitude `1 + 2α`), i.e. `c = (π/2)·n + ((1 + 2α)/2)·log lam` (`n` sous le bord de bande).

⚠️ **Signe dans `landau_widom_logistic`** : l'axiome (`SlepianPollakLandau.lean`) est désormais
**corrigé** — `1 − lam_n(c) = (1 + e^{−π(n − 2c/π)})^{−1}` ; ce fichier formalise la version **correcte** (signe `−`).
-/

import Mathlib

open Real

noncomputable section

/-! ### 1. Le bord de bande et le choix `c = c(lam, β)` -/

/-- Le **choix de bord de bande** : `c = c(lam, β, n) = (π/2)·n − (β/2)·log lam`. C'est la forme
explicite du « prérequis 1 » `c = c(lam, α)` (avec `β` = exposant à fixer). -/
noncomputable def bandEdgeChoice (lam β n : ℝ) : ℝ :=
  (Real.pi / 2) * n - (β / 2) * Real.log lam

/-- **Théorème (Étape 4, PROUVÉ).** Le choix `c = bandEdgeChoice lam β n` positionne `n` à
distance `(β/π)·log lam` **au-dessus** du bord de bande : exactement `π(n − 2c/π) = β·log lam`. -/
theorem bandEdgeChoice_position (lam β n : ℝ) :
    Real.pi * (n - 2 * bandEdgeChoice lam β n / Real.pi) = β * Real.log lam := by
  unfold bandEdgeChoice
  field_simp [Real.pi_ne_zero]
  ring

/-! ### 2. Le gap logistique et sa valeur au bord de bande -/

/-- Le **gap logistique** : `1 − lam_n(c) = (1 + e^{−x})^{−1}` où `x = π(n − 2c/π)` est la
position normalisée par rapport au bord de bande. -/
def logisticGap (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

/-- **Théorème (Étape 4, PROUVÉ).** Au choix de bord de bande (`x = β·log lam`), le gap
logistique vaut `(1 + e^{−β·log lam})^{−1}` ; pour `lam > 0` ceci s'écrit `(1 + lam^{−β})^{−1}`. -/
theorem logisticGap_of_bandEdge (lam β : ℝ) (hlam : 0 < lam) :
    logisticGap (β * Real.log lam) = (1 + lam ^ (-β))⁻¹ := by
  unfold logisticGap
  congr 1
  rw [Real.rpow_def_of_pos hlam]
  rw [show Real.log lam * (-β) = -(β * Real.log lam) by ring]

/-- **Corollaire (Étape 4, PROUVÉ).** Forme « `c = c(lam, β)` » : le gap `1 − lam_n(c)` au choix de
bord de bande est exactement `(1 + lam^{−β})^{−1}` (la « subtilité d'exposant » se réduit au choix
de `β`). -/
theorem bandEdgeChoice_gap (lam β n : ℝ) (hlam : 0 < lam) :
    (1 + Real.exp (-(Real.pi * (n - 2 * bandEdgeChoice lam β n / Real.pi))))⁻¹
      = (1 + lam ^ (-β))⁻¹ := by
  rw [bandEdgeChoice_position lam β n]
  exact logisticGap_of_bandEdge lam β hlam

end
