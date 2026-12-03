/-
# E2aMeasurement.lean — `e_2a` : mesure de l'excès + proximité (corroboration, ⛔ preuve)

Formalisation de l'étape `e_2a` (Lettre §6.6, partie MESURABLE de l'étape restante 2) :
MESURER l'excès `Δ_λ = QW_λ(k_λ) − ϵ(λ)` et la proximité `‖k_λ − η_x‖` (numériquement)
sur `λ ∈ {50,100,200,400}`, pour **corroborer** l'approximation prolate `k_λ ≈ θ_x`.

⚠ **MESURE-EXCLU** : c'est une MESURE, ⛔ une preuve. La borne explicite (l'étape `e_2b`)
ne se conclut PAS d'ici. Les valeurs mesurées proviennent de `excess_probe_b2.py`
(implémentation de référence de `A_λ|H₊` contraint).

Valeurs mesurées (`excess_probe_b2.py`, colonnes EXCESS et defect) :

  | λ   | excès Δ_λ | proximité (defect) |
  |-----|-----------|---------------------|
  | 50  | 0.446     | 0.514               |
  | 100 | 27.403    | 0.463               |
  | 200 | 70.836    | 0.496               |
  | 400 | 9.210     | 0.509               |

⚠ l'excès NAÏF est grand à λ=100,200 car le probe mesure le mode prolate dominant, ⛔
l'ansatz correct `h = c₀h₀+c₄h₄` (Fact 6.2) — cf. `derivation_c_gap_c_exc_e2b_20261128.md` §5.
Politique : les mesures sont des `axiom` (résultats de calcul fini, ⛔ contenu analytique).
-/

import Mathlib
import RiemannHypothesis.E2bErrorControl

open Real

/-! ### 1. La proximité (objet mesuré) -/

/-- La proximité `‖k_λ − η_x‖` (défaut de bande `1 − ⟨h_λ, S h_λ⟩`) — MESURE (⛔ preuve). -/
opaque proximity (lam : ℝ) : ℝ

/-! ### 2. Valeurs mesurées de l'excès (MESURE, ⛔ preuve) -/

/-- Excès mesuré à λ=50. -/
def e2a_excess_50 : ℝ := 0.446

/-- Excès mesuré à λ=100. -/
def e2a_excess_100 : ℝ := 27.403

/-- Excès mesuré à λ=200. -/
def e2a_excess_200 : ℝ := 70.836

/-- Excès mesuré à λ=400. -/
def e2a_excess_400 : ℝ := 9.210

/-! ### 3. Valeurs mesurées de la proximité (MESURE, ⛔ preuve) -/

/-- Proximité (défaut) mesurée à λ=50. -/
def e2a_defect_50 : ℝ := 0.514

/-- Proximité (défaut) mesurée à λ=100. -/
def e2a_defect_100 : ℝ := 0.463

/-- Proximité (défaut) mesurée à λ=200. -/
def e2a_defect_200 : ℝ := 0.496

/-- Proximité (défaut) mesurée à λ=400. -/
def e2a_defect_400 : ℝ := 0.509

/-! ### 4. Statut des mesures (⛔ axiomes : provables trivialement) -/

-- RETIRÉS (inutilisés) : `e2a_excess_measured` et `e2a_proximity_measured`.
--  · `0 ≤ proximity lam` = non-négativité d'une NORME (`norm_nonneg`) ;
--  · `0 ≤ excess lam` = PRINCIPE VARIATIONNEL (`excess = QW_λ(k_λ) − ε₀ ≥ 0` car `ε₀` est le min).
-- Les VALEURS mesurées (`e2a_excess_*`, `e2a_defect_*`) restent la documentation de la mesure.

/-! ### 5. Corroboration (⛔ preuve) — le régime non-trivial -/

/-- **e_2a — constat mesuré.** À λ=50 et λ=400, l'excès est INFÉRIEUR au gap (`Δ < δ`) :
la borne `e_2b` y est non-triviale. À λ=100,200 l'excès NAÏF excède le gap (`Δ > δ`) :
c'est le **mauvais ansatz** du probe, ⛔ une réfutation de `e_2b` (cf. note §5).

Valeurs : `Δ/δ = 0.057 / 1.27 / 1.29 / 0.069` (λ = 50/100/200/400). -/
noncomputable def e2a_excess_gap_ratio_50 : ℝ := 0.446 / 7.838
noncomputable def e2a_excess_gap_ratio_400 : ℝ := 9.210 / 133.344
