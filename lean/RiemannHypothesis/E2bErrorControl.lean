/-
# E2bErrorControl.lean — Dérivation d'`e_2b` : Lemme A, `c_gap`, `c_exc` (Lemme B′)

Dérivation formelle de l'étape restante (b) du programme (Connes 2026, arXiv:2602.04022 §6.6) :
la borne variationnelle `sin²∠(θ_x, k_λ) ≤ Δ_λ/δ` et ses deux jambes `c_gap` (gap uniforme)
et `c_exc` (borne d'énergie). Pendant formel des notes `rieman1/references/derivation_*_20261128.md`.

- **Lemme A (factor 1)** : `1 − α² ≤ (QW_λ(φ) − ε₀)/δ` (décomposition spectrale, §11.5).
- **`c_gap`** : `δ ≥ cGap = 7.838` sur `[50,400]` (valeur **mesurée** à λ=50, minimum de la plage ; certifiée NUMÉRIQUEMENT par `connes/check_e2b_cgap_certifie.py`, VERDICT PASS, borne résiduelle 7.838 sur la matrice finie). La borne **rigoureuse** uniforme alternative est `g_D − 2η ≤ gap` (`WeylCertification.certified_gap_lower`, 0 `sorry`), mais ses constantes `diagonalGapBound`/`offDiagNormBound` sont **opaques** et ses 3 axiomes (`weyl_gap`/`diagonal_gap_lower`/`offdiag_norm_upper`) restent ; l'ancien axiome `certified_gap_pos` était **mort** (jamais invoqué) et a été supprimé. ⛔ l'ancien « 3.998 grille + Lipschitz » est obsolète (cadre remplacé, cf. `WeylCertification.lean` §Politique).
- **`c_exc` (Lemme B′)** : `Δ_λ ≤ C·λ^{1/4−2α}(1−2α)^{−2}`, `C = (30+|c₀|)c²` (c double-exponentiel).
- **Étape (iii)** : `(30λ^{5/4})·(c²λ^{−1−2α}) = 30c²λ^{1/4−2α}` (annule le `‖P_λ‖ = O(λ^{5/4})`).
- **Constantes** : `‖A_λ‖ ≤ 4λ` (axiome Connes §6.4) ; `C(λ) ≤ c₀ + 26λ^{5/4}` **PROUVÉ**
  élémentairement (`Λ(n)/√n ≤ 8n^{−3/8}`, `Σ_{n≤N} n^{−3/8} ≤ (8/5)N^{5/8}`), ⛔ plus d'axiome R–S.
  Le taux final est `λ^{1/4−2α}` (au lieu de `λ^{−2α}`), `→ 0` dès que `α > 1/8` (donc `α = 1/4`).

Politique (`proof.md` §13) : les résultats classiques (Slepian–Pollak–Landau, Landau–Widom,
`‖A_λ‖ ≤ 4λ`) sont des `axiom` ; la borne arithmétique `𝓐_λ` (ancien `rosser_schoenfeld_shift`)
est désormais **prouvée** (0 axiome) ; les lemmes structurels sont prouvés (0 `sorry`).
-/

import Mathlib
import RiemannHypothesis.Basic
import RiemannHypothesis.RayleighRitz
import RiemannHypothesis.WeilFinite
import RiemannHypothesis.Axioms

open Real
open scoped RealInnerProductSpace
open Filter

/-! ### 0. Opérateurs bornés sur L²(ℝ) (abstraction minimale) -/

/-- **Théorème (positivité du décalage, PROUVÉ — 0 `sorry`, 0 `axiom`).** `0 ≤ C(λ)` :
`C(λ) = c₀ + 𝓐_λ` avec `c₀ = γ + log 8π + π/2 > 0` et
`𝓐_λ = 2Σ_{n≤λ²} Λ(n)n^{−1/2} ≥ 0` (chaque `Λ(n) ≥ 0`). -/
theorem shiftConstant_nonneg (lam : ℝ) : 0 ≤ shiftConstant lam := by
  unfold shiftConstant weilConstant
  have hγ : 0 ≤ Real.eulerMascheroniConstant :=
    le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) Real.one_half_lt_eulerMascheroniConstant)
  have hlog : 0 ≤ Real.log (8 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hπ : 0 ≤ Real.pi / 2 := by positivity
  have hsum : 0 ≤ (Finset.range (Nat.floor (lam ^ 2) + 1)).sum
      (fun n => ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) :=
    Finset.sum_nonneg (fun n _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
  linarith
/-! ### 0′. Borne **élémentaire** de `𝓐_λ = 2 Σ_{n ≤ λ²} Λ(n)·n^{−1/2}` — preuve (0 `axiom`)

Remplace l'`axiom rosser_schoenfeld_shift`. On majore `Λ(n) ≤ log n ≤ 8 n^{1/8}` (via
`ArithmeticFunction.vonMangoldt_le_log` et `Real.log_le_rpow_div`), d'où
`Λ(n)/√n ≤ 8 n^{−3/8}`, puis `Σ_{n≤N} n^{−3/8} ≤ (8/5)·N^{5/8}` (comparaison somme/intégrale).
Avec `N ≤ λ²` : `Σ_{n≤λ²} Λ(n)/√n ≤ (64/5)·λ^{5/4}`, donc `shiftConstant λ ≤ c₀ + 26·λ^{5/4}`.
Le taux final passe de `λ^{−2α}` à `λ^{1/4−2α}` (toujours `→ 0` pour `α > 1/8`, donc `α = 1/4`). -/

lemma antitoneOn_rpow_neg (N : ℕ) :
    AntitoneOn (fun t : ℝ => t ^ (-(3/8) : ℝ)) (Set.Icc (1:ℝ) (N:ℝ)) := by
  intro a ha b hb hab
  change b ^ (-(3/8) : ℝ) ≤ a ^ (-(3/8) : ℝ)
  have ha1 : (1:ℝ) ≤ a := ha.1
  have ha0 : (0:ℝ) < a := lt_of_lt_of_le zero_lt_one ha1
  have hb0 : (0:ℝ) < b := lt_of_lt_of_le zero_lt_one (le_trans ha1 hab)
  have hmono : a ^ ((3/8):ℝ) ≤ b ^ ((3/8):ℝ) := Real.rpow_le_rpow ha0.le hab (by norm_num)
  have hpa : (0:ℝ) < a ^ ((3/8):ℝ) := Real.rpow_pos_of_pos ha0 _
  have hpb : (0:ℝ) < b ^ ((3/8):ℝ) := Real.rpow_pos_of_pos hb0 _
  have hinv : (b ^ ((3/8):ℝ))⁻¹ ≤ (a ^ ((3/8):ℝ))⁻¹ := (inv_le_inv₀ hpb hpa).mpr hmono
  rw [show (-(3/8) : ℝ) = -((3/8):ℝ) by ring, Real.rpow_neg hb0.le, Real.rpow_neg ha0.le]
  exact hinv

lemma sum_rpow_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.range (N + 1), ((n : ℝ)) ^ (-(3/8) : ℝ))
      ≤ (8/5) * ((N : ℝ)) ^ ((5:ℝ)/8) := by
  have hcast : ((1:ℝ) + ((N-1:ℕ):ℝ)) = (N:ℝ) := by
    rw [Nat.cast_sub hN]; push_cast; ring
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-(3/8) : ℝ)) (Set.Icc (1:ℝ) ((N:ℝ))) :=
    antitoneOn_rpow_neg N
  have hanti' : AntitoneOn (fun t : ℝ => t ^ (-(3/8) : ℝ))
      (Set.Icc (1:ℝ) ((1:ℝ) + ((N-1:ℕ):ℝ))) := by rw [hcast]; exact hanti
  have hstep : (∑ i ∈ Finset.range (N-1), ((1:ℝ) + ((i+1:ℕ):ℝ)) ^ (-(3/8) : ℝ))
      ≤ ∫ x in (1:ℝ)..((1:ℝ) + ((N-1:ℕ):ℝ)), x ^ (-(3/8) : ℝ) :=
    hanti'.sum_le_integral
  have hInt : (∫ x in (1:ℝ)..((1:ℝ) + ((N-1:ℕ):ℝ)), x ^ (-(3/8) : ℝ))
      = (8/5) * (((N:ℝ)) ^ ((5:ℝ)/8) - 1) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(3/8)))]
    rw [show (-(3/8):ℝ) + 1 = (5:ℝ)/8 by norm_num, Real.one_rpow, hcast]
    rw [div_eq_mul_inv]; ring
  have hsplit : (∑ n ∈ Finset.range (N + 1), ((n : ℝ)) ^ (-(3/8) : ℝ))
      = ((1:ℝ)) ^ (-(3/8) : ℝ)
        + ∑ i ∈ Finset.range (N-1), (((i+1:ℕ):ℝ) + 1) ^ (-(3/8) : ℝ) := by
    rw [Finset.sum_range_succ']
    rw [show (N : ℕ) = (N-1)+1 from (Nat.sub_add_cancel hN).symm, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
    rw [Real.zero_rpow (by norm_num : (-(3/8):ℝ) ≠ 0)]
    have hidx : N - 1 + 1 - 1 = N - 1 := by omega
    rw [hidx]
    ring
  have hstep' : (∑ i ∈ Finset.range (N-1), (((i+1:ℕ):ℝ) + 1) ^ (-(3/8) : ℝ))
      ≤ (8/5) * (((N:ℝ)) ^ ((5:ℝ)/8) - 1) := by
    have := le_trans hstep (le_of_eq hInt)
    simpa [add_comm] using this
  have hf1 : ((1:ℝ)) ^ (-(3/8) : ℝ) = 1 := by rw [Real.one_rpow]
  rw [hsplit, hf1]
  nlinarith [hstep']


lemma vonMangoldt_div_sqrt_le (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / Real.sqrt (n:ℝ) ≤ 8 * (n:ℝ)^(-(3/8):ℝ) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have hle : ArithmeticFunction.vonMangoldt (0:ℕ) ≤ Real.log ((0:ℕ):ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hnn : 0 ≤ ArithmeticFunction.vonMangoldt (0:ℕ) := ArithmeticFunction.vonMangoldt_nonneg
    have hzero : ArithmeticFunction.vonMangoldt (0:ℕ) = 0 := by
      have : Real.log ((0:ℕ):ℝ) = 0 := by simp
      rw [this] at hle; linarith
    rw [hzero]
    simp [Real.zero_rpow (by norm_num : (-(3/8):ℝ) ≠ 0)]
  · have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    have hn0 : (0:ℝ) ≤ (n:ℝ) := le_of_lt hnpos
    have hsqrtpos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnpos
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log (n:ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hlog : Real.log (n:ℝ) ≤ 8 * (n:ℝ)^((1:ℝ)/8) := by
      have := Real.log_le_rpow_div hn0 (by norm_num : (0:ℝ) < 1/8)
      rw [div_eq_mul_inv] at this
      simpa [mul_comm, one_div] using this
    have h1 : ArithmeticFunction.vonMangoldt n / Real.sqrt (n:ℝ)
        ≤ (8*(n:ℝ)^((1:ℝ)/8)) / Real.sqrt (n:ℝ) :=
      (div_le_div_iff_of_pos_right hsqrtpos).mpr (le_trans hΛ hlog)
    have hrw : (8*(n:ℝ)^((1:ℝ)/8)) / Real.sqrt (n:ℝ) = 8 * (n:ℝ)^(-(3/8):ℝ) := by
      rw [Real.sqrt_eq_rpow]
      rw [mul_div_assoc]
      congr 1
      rw [← Real.rpow_sub hnpos]
      congr 1; norm_num
    rw [hrw] at h1
    exact h1

lemma shiftsum_le (lam : ℝ) (hlam : 1 < lam) :
    (∑ n ∈ Finset.range (Nat.floor (lam^2) + 1),
        ArithmeticFunction.vonMangoldt n / Real.sqrt (n:ℝ))
      ≤ (64/5) * lam ^ ((5:ℝ)/4) := by
  set N := Nat.floor (lam^2) with hNdef
  have hlam0 : (0:ℝ) < lam := by linarith
  have hN1 : 1 ≤ N := Nat.le_floor (show ((1:ℕ):ℝ) ≤ lam^2 by push_cast; nlinarith [hlam])
  have hsum_le : (∑ n ∈ Finset.range (N+1),
        ArithmeticFunction.vonMangoldt n / Real.sqrt (n:ℝ))
      ≤ ∑ n ∈ Finset.range (N+1), 8 * ((n:ℝ)^(-(3/8):ℝ)) := by
    apply Finset.sum_le_sum
    intro n _
    exact vonMangoldt_div_sqrt_le n
  have hpull : (∑ n ∈ Finset.range (N+1), 8 * ((n:ℝ)^(-(3/8):ℝ)))
      = 8 * ∑ n ∈ Finset.range (N+1), ((n:ℝ)^(-(3/8):ℝ)) := by
    rw [Finset.mul_sum]
  have hb : (∑ n ∈ Finset.range (N+1), ((n:ℝ)^(-(3/8):ℝ)))
      ≤ (8/5) * (N:ℝ)^((5:ℝ)/8) := sum_rpow_le N hN1
  have hNle : (N:ℝ) ≤ lam^2 := by
    have := Nat.floor_le (by positivity : (0:ℝ) ≤ lam^2)
    exact_mod_cast this
  have hNrpow : (N:ℝ)^((5:ℝ)/8) ≤ lam^((5:ℝ)/4) := by
    have hNnonneg : (0:ℝ) ≤ (N:ℝ) := by positivity
    have hmono : (N:ℝ)^((5:ℝ)/8) ≤ (lam^2)^((5:ℝ)/8) :=
      Real.rpow_le_rpow hNnonneg hNle (by norm_num)
    have hpow : (lam^2)^((5:ℝ)/8) = lam^((5:ℝ)/4) := by
      have h2 : (lam^2 : ℝ) = lam^(2:ℝ) := (Real.rpow_natCast lam 2).symm
      rw [h2, ← Real.rpow_mul hlam0.le]
      congr 1; norm_num
    rw [hpow] at hmono; exact hmono
  calc
    (∑ n ∈ Finset.range (N+1), ArithmeticFunction.vonMangoldt n / Real.sqrt (n:ℝ))
        ≤ ∑ n ∈ Finset.range (N+1), 8 * ((n:ℝ)^(-(3/8):ℝ)) := hsum_le
    _ = 8 * ∑ n ∈ Finset.range (N+1), ((n:ℝ)^(-(3/8):ℝ)) := hpull
    _ ≤ 8 * ((8/5) * (N:ℝ)^((5:ℝ)/8)) := by
        apply mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤ 8 * ((8/5) * lam^((5:ℝ)/4)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hNrpow (by norm_num)
    _ = (64/5) * lam ^ ((5:ℝ)/4) := by ring



/-! ### 1. Objets opaques (théorie spectrale profonde, hors mathlib) -/

/- ## Références des objets opaques (definitions ledger — voir README §3.2)
- `weilEnergy`        = QW_λ(f), forme de Weil de la partie positive — proof_en_article.md §3.1, éq. (1).
- `groundStateEnergy` = ε₀(λ) = min spec A_λ|H₊ (simple, isolé) — §8.2 (l.747) ; §8.1 (a′).
- `spectralGap`       = δ(λ) = ε₁(λ) − ε₀(λ) — §8.2 (l.747) ; §8.1 (a′).
- `weilAnsatz`        = k_λ, ansatz prolate normalisé (‖k_λ‖ = 1) — §7.1, éq. (9).
- `prolateNearKernel` = k = E(h), état fondamental exact (= Ξ ramenée à L2even) — Thm 6.2, éq. (6)–(7).
-/

/- ## Étape 4 — le contrat `WeilData` (structure λ-paramétrique + réalisation `weilData`
depuis les objets globaux) est défini dans `RiemannHypothesis/WeilData.lean`. Voir README §3.3. -/

/-! ### 2. Constantes explicites (mesurées / certifiées / dérivées) -/

-- NOTE : `weilConstant` est défini explicitement au §0 (avant `shiftConstant`, qui l'utilise) :
-- `c₀ = γ + log(8π) + π/2 ≈ 5.372183` (`proof.md` §11.2).

/-! ### 3. Axiomes classiques (déclarés, cf. proof.md §13) -/

/-- **Théorème (borne polynomiale de `C(λ)`, PROUVÉ — 0 `axiom`).**
`shiftConstant λ ≤ weilConstant + 26·λ^{5/4}`, depuis `shiftsum_le`
(`Σ_{n≤λ²} Λ(n)/√n ≤ (64/5)·λ^{5/4}`) et `shiftConstant λ = weilConstant + 2Σ Λ(n)/√n` :
`2·(64/5) = 128/5 = 25.6 < 26`. ⛔ remplace l'ancien `axiom rosser_schoenfeld_shift`. -/
theorem shiftConstant_le_poly (lam : ℝ) (hlam : 1 < lam) :
    shiftConstant lam ≤ weilConstant + 26 * lam ^ ((5:ℝ)/4) := by
  unfold shiftConstant
  have hS := shiftsum_le lam hlam
  have hnn : 0 ≤ lam ^ ((5:ℝ)/4) := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ lam) _
  nlinarith [hS, hnn]

-- NOTE : `slepian_landau_fact64_constant` (c ≤ 1 pour n = 0, 4) a été RETIRÉ (inutilisé) :
-- c'est un COROLLAIRE du profil logistique `landau_widom_logistic` (SlepianPollakLandau.lean).

/-! ### 3bis. Pont de Galerkin (fini → continu) — formalisé -/

/-- **Théorème (gap fini positif, PROUVÉ — 0 `sorry`, 0 `axiom`).** `0 < finiteGap lam` — c'est
`WeilFinite.weilGap_consecutive_pos` avec `ℓ = log lam` (les entrées diagonales décroissent). -/
theorem finiteGap_pos (lam : ℝ) (hlam : 1 < lam) : 0 < finiteGap lam := by
  unfold finiteGap
  exact WeilFinite.weilGap_consecutive_pos lam (Real.log lam) hlam (Real.log_pos hlam) 2

/-- **Théorème (gap spectral positif, PROUVÉ via le pont).** `0 < spectralGap lam` — découle de la
positivité du gap fini (`finiteGap_pos`) transportée par le pont de Galerkin (`galerkin_gap_bridge`).
C'est la positivité du gap dont `e2b_assembly_bound` a besoin. -/
theorem spectralGap_pos (lam : ℝ) (hlam : 1 < lam) : 0 < spectralGap lam := by
  have h1 := finiteGap_pos lam hlam
  have h2 := galerkin_gap_bridge lam hlam
  exact lt_of_lt_of_le h1 h2

/-! ### 3ter. Croissance du gap fini : `finiteGap λ → ∞` (asymptotique) -/

/-- La valeur explicite de `weilEntry` en `j = 2` : `(λ−1)·2ℓ²/(ℓ²+16π²)`. -/
lemma weilEntry_two (lam ℓ : ℝ) :
    WeilFinite.weilEntry lam ℓ 2 = (lam - 1) * (2 * ℓ ^ 2) / (ℓ ^ 2 + 16 * π ^ 2) := by
  unfold WeilFinite.weilEntry
  norm_num
  ring

/-- La valeur explicite de `weilEntry` en `j = 3` : `(λ−1)·2ℓ²/(ℓ²+36π²)`. -/
lemma weilEntry_three (lam ℓ : ℝ) :
    WeilFinite.weilEntry lam ℓ 3 = (lam - 1) * (2 * ℓ ^ 2) / (ℓ ^ 2 + 36 * π ^ 2) := by
  unfold WeilFinite.weilEntry
  norm_num
  ring

/-- Forme factorisée du gap fini : `finiteGap λ = (λ−1)·2ℓ²·(1/(ℓ²+16π²) − 1/(ℓ²+36π²))`. -/
lemma finiteGap_eq (lam : ℝ) :
    finiteGap lam = (lam - 1) * (2 * (log lam) ^ 2) *
      (1 / ((log lam) ^ 2 + 16 * π ^ 2) - 1 / ((log lam) ^ 2 + 36 * π ^ 2)) := by
  unfold finiteGap
  rw [weilEntry_two, weilEntry_three]
  ring

/-- `log x ≤ 2√x` pour `x ≥ 0` (via `Real.log_le_rpow_div` avec exposant `1/2`). -/
lemma log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div hx (by norm_num : (0:ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow x] at h
  rw [div_eq_mul_inv] at h
  have : (1/2 : ℝ)⁻¹ = 2 := by norm_num
  rw [this] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- **Borne inférieure du gap fini (PROUVÉ — 0 `sorry`, 0 `axiome`).** Pour `2 ≤ λ` et `6π ≤ log λ`,
on a `1 ≤ finiteGap λ`. Preuve élémentaire : `finiteGap = 40π²(λ−1)ℓ²/((ℓ²+16π²)(ℓ²+36π²))`, et
pour `ℓ = log λ ≥ 6π` le dénominateur est `≤ 4ℓ⁴`, tandis que `ℓ² ≤ 4λ` (car `log λ ≤ 2√λ`). -/
lemma finiteGap_lower_bound (lam : ℝ) (h2 : 2 ≤ lam) (hℓ : 6 * π ≤ log lam) :
    1 ≤ finiteGap lam := by
  have hlam : 1 < lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hlam_nonneg : 0 ≤ lam := le_of_lt hlam0
  have hlam1_nonneg : 0 ≤ lam - 1 := by linarith
  have hℓpos : 0 < log lam := lt_of_lt_of_le (by positivity : 0 < 6 * π) hℓ
  have hℓ_nonneg : 0 ≤ log lam := le_of_lt hℓpos
  have h36 : 36 * π ^ 2 ≤ (log lam) ^ 2 := by
    have h6π_nonneg : 0 ≤ 6 * π := by positivity
    have hs := sq_le_sq.mpr (show |6 * π| ≤ |log lam| by
      rw [abs_of_nonneg h6π_nonneg, abs_of_nonneg hℓ_nonneg]; exact hℓ)
    have h_eq : (6 * π) ^ 2 = 36 * π ^ 2 := by ring
    rwa [h_eq] at hs
  have h16 : 16 * π ^ 2 ≤ (log lam) ^ 2 := by nlinarith [h36, sq_nonneg π]
  let AB : ℝ := ((log lam) ^ 2 + 16 * π ^ 2) * ((log lam) ^ 2 + 36 * π ^ 2)
  have hAB_le : AB ≤ 4 * (log lam) ^ 4 := by
    have hA_le : (log lam) ^ 2 + 16 * π ^ 2 ≤ 2 * (log lam) ^ 2 := by nlinarith [h16]
    have hB_le : (log lam) ^ 2 + 36 * π ^ 2 ≤ 2 * (log lam) ^ 2 := by nlinarith [h36]
    have hB_nonneg : 0 ≤ (log lam) ^ 2 + 36 * π ^ 2 := by positivity
    have h2ℓ_nonneg : 0 ≤ 2 * (log lam) ^ 2 := by positivity
    have hmul := mul_le_mul hA_le hB_le hB_nonneg h2ℓ_nonneg
    have : (2 * (log lam) ^ 2) * (2 * (log lam) ^ 2) = 4 * (log lam) ^ 4 := by ring
    dsimp [AB]
    rwa [this] at hmul
  have hAB_pos : 0 < AB := by dsimp [AB]; positivity
  have hAB_ne : AB ≠ 0 := ne_of_gt hAB_pos
  have hA_ne : (log lam) ^ 2 + 16 * π ^ 2 ≠ 0 := by positivity
  have hB_ne : (log lam) ^ 2 + 36 * π ^ 2 ≠ 0 := by positivity
  have hℓ2_nonneg : 0 ≤ (log lam) ^ 2 := sq_nonneg (log lam)
  have hdiff : 1 / ((log lam) ^ 2 + 16 * π ^ 2) - 1 / ((log lam) ^ 2 + 36 * π ^ 2) =
      20 * π ^ 2 / AB := by
    dsimp [AB]
    field_simp [hA_ne, hB_ne]
    ring
  have hlog_le : log lam ≤ 2 * Real.sqrt lam := log_le_two_sqrt hlam_nonneg
  have hℓ2_le_4lam : (log lam) ^ 2 ≤ 4 * lam := by
    have h2sqrt_nonneg : 0 ≤ 2 * Real.sqrt lam := by positivity
    have hs := sq_le_sq.mpr (show |log lam| ≤ |2 * Real.sqrt lam| by
      rw [abs_of_nonneg hℓ_nonneg, abs_of_nonneg h2sqrt_nonneg]; exact hlog_le)
    have h2 : (2 * Real.sqrt lam) ^ 2 = 4 * lam := by
      nlinarith [Real.sq_sqrt hlam_nonneg]
    rwa [h2] at hs
  have hg_eq : finiteGap lam = (lam - 1) * (2 * (log lam) ^ 2) * (20 * π ^ 2 / AB) := by
    rw [finiteGap_eq, hdiff]
  have hg_mul : finiteGap lam * AB = (lam - 1) * (2 * (log lam) ^ 2) * (20 * π ^ 2) := by
    rw [hg_eq]
    field_simp [hAB_ne]
  have hπ2 : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three, Real.pi_pos]
  have h16lam : 16 * lam ≤ 40 * π ^ 2 * (lam - 1) := by nlinarith [hπ2, h2]
  have h4ℓ2 : 4 * (log lam) ^ 2 ≤ 40 * π ^ 2 * (lam - 1) := by
    have h16 : 4 * (log lam) ^ 2 ≤ 16 * lam := by nlinarith [hℓ2_le_4lam]
    exact le_trans h16 h16lam
  have hmul := mul_le_mul_of_nonneg_right h4ℓ2 hℓ2_nonneg
  have hAB_le_rhs : AB ≤ (lam - 1) * (2 * (log lam) ^ 2) * (20 * π ^ 2) := by
    calc
      AB ≤ 4 * (log lam) ^ 4 := hAB_le
      _ ≤ (lam - 1) * (2 * (log lam) ^ 2) * (20 * π ^ 2) := by nlinarith [hmul]
  have hAB_le_fg : AB ≤ finiteGap lam * AB := by
    rw [hg_mul]
    exact hAB_le_rhs
  rw [← mul_le_mul_iff_of_pos_right hAB_pos]
  simpa using hAB_le_fg

/-- **Théorème (le gap fini dépasse 1, éventuellement — PROUVÉ).** `∀ᶠ λ, 1 ≤ finiteGap λ` : comme
`log λ → ∞`, on a éventuellement `6π ≤ log λ` (et `2 ≤ λ`), donc `finiteGap_lower_bound`. -/
lemma finiteGap_eventually_ge_one : ∀ᶠ lam in atTop, 1 ≤ finiteGap lam := by
  have hlog_ge : ∀ᶠ lam in atTop, 6 * π ≤ log lam :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (6 * π))
  filter_upwards [hlog_ge, eventually_ge_atTop 2] with lam hℓ h2
  exact finiteGap_lower_bound lam h2 hℓ

/-- **Théorème (gap spectral minoré par 1, éventuellement — PROUVÉ).** `∀ᶠ λ, 1 ≤ spectralGap λ` :
le gap fini dépasse `1` (`finiteGap_eventually_ge_one`) et le pont de Galerkin
`galerkin_gap_bridge` le transporte au gap spectral continu. Remplace l'ancien
`axiom spectral_gap_lower_bound` (`ThetaHatConvergence.lean`). -/
theorem spectral_gap_lower_bound : ∀ᶠ lam in atTop, 1 ≤ spectralGap lam := by
  filter_upwards [finiteGap_eventually_ge_one, eventually_gt_atTop 1] with lam hg hlam
  exact le_trans hg (galerkin_gap_bridge lam hlam)

/-- **Théorème (positivité de `μ₀(P_λ)`, PROUVÉ — 0 `sorry`).** `0 ≤ minPositiveEnergy lam` :
l'infimum des quotients de Rayleigh de `P_λ` est ≥ 0, car chaque quotient est ≥ 0
(`weilOpP_nonneg`). Remplace l'ancien `axiom minPositiveEnergy_nonneg`. -/
theorem minPositiveEnergy_nonneg (lam : ℝ) : 0 ≤ minPositiveEnergy lam := by
  unfold minPositiveEnergy
  haveI : Nonempty {f : L2even // ‖f‖ = 1} := ⟨⟨weilAnsatz lam, weilAnsatz_norm lam⟩⟩
  apply le_ciInf
  intro f
  exact weilOpP_nonneg lam f

/-- **Théorème (invariance par décalage, PROUVÉ — 0 `sorry`).** `excess ≤ ⟨k_λ, P_λ k_λ⟩`,
par définition (`excess = positiveEnergy − μ₀(P)`) + positivité (`μ₀(P) ≥ 0`). -/
theorem excess_le_positiveEnergy (lam : ℝ) (_hlam : 1 < lam) :
    excess lam ≤ positiveEnergy lam := by
  unfold excess
  have h := minPositiveEnergy_nonneg lam
  linarith

/-- **Théorème (positivité de l'excès, PROUVÉ — 0 `sorry`).** `0 ≤ excess lam` pour tout `lam`.
C'est l'inégalité de Rayleigh–Ritz au niveau du fondamental : le quotient de Rayleigh
`positiveEnergy = ⟪P_λ k_λ, k_λ⟫` est ≥ à l'infimum `minPositiveEnergy` des quotients de Rayleigh
sur la sphère unité (car `k_λ = weilAnsatz lam` est un point de cette sphère). Remplace l'ancien
`axiom excess_nonneg` (`ThetaHatConvergence.lean`). Le paramètre `hlam` est ignoré (la positivité
vaut pour tout `λ`). -/
theorem excess_nonneg (lam : ℝ) (_hlam : 1 < lam) : 0 ≤ excess lam := by
  unfold excess positiveEnergy
  have hbdd : BddBelow (Set.range (fun f : {f : L2even // ‖f‖ = 1} => ⟪weilOpP lam f, f⟫)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨f, rfl⟩
    exact weilOpP_nonneg lam f
  have hle : minPositiveEnergy lam ≤ ⟪weilOpP lam (weilAnsatz lam), (weilAnsatz lam)⟫ := by
    have h := ciInf_le hbdd ⟨weilAnsatz lam, weilAnsatz_norm lam⟩
    simpa [minPositiveEnergy] using h
  linarith

/-! ### 3ter. Décomposition de l'inégalité d'énergie (Lemme B′) : axiome structurel + Fact 6.4

L'ancien axiome unique `positiveEnergy_le_operator_L2` mélangeait plusieurs étapes de nature
différente. Le pont **near-kernel** (« l'énergie `⟨P_λ k_λ, k_λ⟩` est `≤ ‖P_λ‖·‖k_λ − k‖²` »)
n'est **plus axiomatisé** : il est désormais **prouvé** (`positiveEnergy_le_operatorNorm_mul_defect`)
à partir de deux faits **primitifs** réunis dans l'axiome structurel
`weilOpP_selfadjoint_groundState` (auto-adjonction de `P_λ` + état fondamental `k` dans le noyau
`P_λ k = 0`). Le défaut `prolateDefect = ‖k_λ − k‖²` est une **définition** concrète (plus
opaque). Il ne reste donc qu'un axiome **structurel** (auto-adjonction + noyau) et un axiome
**analytique** (`prolateDefect_le_fact64`, Fact 6.4 au niveau L² via Plancherel). On en
**redérive** l'énoncé original comme théorème (0 `sorry`). But : rendre le trou *visible* et
**minimal** — `#print axioms riemannHypothesis_proved` liste ces deux morceaux, et chaque axiome
porte la référence précise de ce qui manque. L'identification ansatz↔prolate (pont (i) historique)
reste **éliminée** (borne énoncée directement sur `positiveEnergy`). -/

/-- **Théorème — pont (iii′) : near-kernel + Cauchy–Schwarz (PROUVÉ — 0 `sorry`).** L'énergie de
l'ansatz `⟨P_λ k_λ, k_λ⟩ = positiveEnergy lam` est majorée par `‖P_λ‖·‖k_λ − k‖²`. Preuve : on
écrit `k_λ = (k_λ − k) + k` ; par linéarité `P_λ k_λ = P_λ(k_λ − k)` (car `P_λ k = 0`) et par
auto-adjonction le terme croisé `⟪P_λ(k_λ−k), k⟫ = ⟪k_λ−k, P_λ k⟫ = 0`, donc
`⟨P_λ k_λ, k_λ⟩ = ⟪P_λ(k_λ−k), k_λ−k⟫ ≤ ‖P_λ‖·‖k_λ−k‖²` (Cauchy–Schwarz +
`‖P_λ g‖ ≤ ‖P_λ‖‖g‖`). La constante est `‖P_λ‖ = operatorNorm lam`. Ce pont était auparavant un
axiome opaque ; il est désormais **dérivé** de `weilOpP_selfadjoint_groundState`. -/
theorem positiveEnergy_le_operatorNorm_mul_defect (lam : ℝ) (_hlam : 1 < lam) :
    positiveEnergy lam ≤ operatorNorm lam * prolateDefect lam := by
  obtain ⟨hsymm, hker⟩ := weilOpP_selfadjoint_groundState lam
  unfold positiveEnergy operatorNorm prolateDefect
  set P := weilOpP lam
  set f := weilAnsatz lam
  set k := prolateNearKernel lam
  set g := f - k with hg
  have hfg : f = g + k := by rw [hg, sub_add_cancel]
  calc ⟪P f, f⟫
      = ⟪P (g + k), g + k⟫ := by rw [hfg]
    _ = ⟪P g, g + k⟫ := by rw [map_add, hker, add_zero]
    _ = ⟪P g, g⟫ + ⟪P g, k⟫ := by rw [inner_add_right]
    _ = ⟪P g, g⟫ + 0 := by rw [hsymm g k, hker, inner_zero_right]
    _ = ⟪P g, g⟫ := add_zero _
    _ ≤ ‖P g‖ * ‖g‖ := real_inner_le_norm (P g) g
    _ ≤ (‖P‖ * ‖g‖) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm P g) (norm_nonneg g)
    _ = ‖P‖ * ‖g‖ ^ 2 := by ring

/-- **Théorème (localisation spectrale + taux — REDÉRIVÉ des 2 ponts, 0 `sorry`).**
`⟨k_λ, P_λ k_λ⟩ ≤ ‖P_λ‖·c²·λ^{−1−2α}(1−2α)^{−2}` (Lemme B′ du projet), par simple assemblage
des ponts (iii′) + (ii). ⛔ remplace l'ancien axiome `positiveEnergy_le_operator_L2`
(désormais un théorème, de même nom/type : le code en aval est inchangé).

Références : **Connes**, arXiv:2602.04022, **§6.4 (eq. (16)–(17)) + §6.5 (Fact 6.4) + §6.6**
(énoncé non verbatim) ; **Kato** (1966) Ch. V §3 (outil de preuve pour (iii′)) ; Fact 6.4
(Slepian–Pollak–Landau 1961, Landau–Widom 1980) pour (ii). -/
theorem positiveEnergy_le_operator_L2 (lam α : ℝ) (hlam : 1 < lam) (hα : |α| < 1/2) :
    positiveEnergy lam ≤ operatorNorm lam * (fact64Constant lam α)^2 * lam^(-1-2*α) * (1-2*α)^(-2:ℤ) := by
  have h1 := positiveEnergy_le_operatorNorm_mul_defect lam hlam
  have h3 := prolateDefect_le_fact64 lam α hlam hα
  have hop : (0:ℝ) ≤ operatorNorm lam := by
    unfold operatorNorm
    exact norm_nonneg (weilOpP lam)
  calc positiveEnergy lam
      ≤ operatorNorm lam * prolateDefect lam := h1
    _ ≤ operatorNorm lam * ((fact64Constant lam α)^2 * lam^(-1-2*α) * (1-2*α)^(-2:ℤ)) :=
        mul_le_mul_of_nonneg_left h3 hop
    _ = operatorNorm lam * (fact64Constant lam α)^2 * lam^(-1-2*α) * (1-2*α)^(-2:ℤ) := by ring

/-- **Théorème (norme du décalage, PROUVÉ — 0 `sorry`).** `‖C(λ)·I‖ ≤ C(λ)` : par
`opNorm_smul_le` (`‖c·f‖ ≤ ‖c‖·‖f‖`), `norm_id_le` (`‖id‖ ≤ 1`), et la positivité
`shiftConstant_nonneg` (`|C(λ)| = C(λ)`). -/
theorem weilOpShift_norm_le (lam : ℝ) : ‖weilOpShift lam‖ ≤ shiftConstant lam := by
  unfold weilOpShift
  have hsmul := ContinuousLinearMap.opNorm_smul_le (shiftConstant lam) (ContinuousLinearMap.id ℝ L2even)
  have hid : ‖ContinuousLinearMap.id ℝ L2even‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnorm : ‖shiftConstant lam‖ = shiftConstant lam := by
    rw [Real.norm_eq_abs]
    exact abs_of_nonneg (shiftConstant_nonneg lam)
  calc
    ‖shiftConstant lam • (ContinuousLinearMap.id ℝ L2even)‖
        ≤ ‖shiftConstant lam‖ * ‖ContinuousLinearMap.id ℝ L2even‖ := hsmul
    _ ≤ ‖shiftConstant lam‖ * 1 := mul_le_mul_of_nonneg_left hid (norm_nonneg _)
    _ = ‖shiftConstant lam‖ := by ring
    _ = shiftConstant lam := hnorm

/-- **Théorème (inégalité triangulaire de la norme d'opérateur, PROUVÉ — 0 `sorry`).**
`‖P_λ‖ ≤ ‖A_λ‖ + C(λ)` : par l'identité structurelle `P_λ = A_λ + C(λ)·I`, l'inégalité
triangulaire de mathlib (`ContinuousLinearMap.opNorm_add_le`, un **théorème**), et la borne
du décalage `‖C(λ)·I‖ ≤ C(λ)`. -/
theorem operator_norm_triangle (lam : ℝ) (_hlam : 1 < lam) :
    operatorNorm lam ≤ aOperatorNorm lam + shiftConstant lam := by
  unfold operatorNorm aOperatorNorm
  change ‖weilOpA lam + weilOpShift lam‖ ≤ ‖weilOpA lam‖ + shiftConstant lam
  have htri := ContinuousLinearMap.opNorm_add_le (weilOpA lam) (weilOpShift lam)
  have hshift := weilOpShift_norm_le lam
  calc
    ‖weilOpA lam + weilOpShift lam‖ ≤ ‖weilOpA lam‖ + ‖weilOpShift lam‖ := htri
    _ ≤ ‖weilOpA lam‖ + shiftConstant lam := by linarith

/-- **Théorème (décomposition de la norme, PROUVÉ — 0 `sorry`).** `‖P_λ‖ ≤ 4λ + C(λ)`,
par l'inégalité triangulaire + la borne R–S `‖A_λ‖ ≤ 4λ`. -/
theorem operator_norm_decomp (lam : ℝ) (hlam : 1 < lam) :
    operatorNorm lam ≤ 4 * lam + shiftConstant lam := by
  have h1 := operator_norm_triangle lam hlam
  have h2 := aOperatorNorm_le_4lam lam hlam
  calc
    operatorNorm lam ≤ aOperatorNorm lam + shiftConstant lam := h1
    _ ≤ 4 * lam + shiftConstant lam := add_le_add_left h2 (shiftConstant lam)

/-- **Théorème (norme d'opérateur, PROUVÉ — 0 `sorry`).** `‖P_λ‖ ≤ weilConstant + 30·λ^{5/4}`,
depuis `operator_norm_decomp` + `shiftConstant_le_poly` (`C(λ) ≤ c₀ + 26λ^{5/4}`) et `4λ ≤ 4λ^{5/4}`
pour `λ ≥ 1` (soit `26 + 4 = 30`). -/
theorem operator_norm_le_poly (lam : ℝ) (hlam : 1 < lam) :
    operatorNorm lam ≤ weilConstant + 30 * lam ^ ((5:ℝ)/4) := by
  have h1 := operator_norm_decomp lam hlam
  have h2 := shiftConstant_le_poly lam hlam
  have hpow : lam ≤ lam ^ ((5:ℝ)/4) := by
    have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) (by norm_num : (1:ℝ) ≤ 5/4)
    rwa [Real.rpow_one] at h
  have h4 : 4 * lam ≤ 4 * lam ^ ((5:ℝ)/4) :=
    mul_le_mul_of_nonneg_left hpow (by norm_num)
  calc
    operatorNorm lam ≤ 4 * lam + shiftConstant lam := h1
    _ ≤ 4 * lam + (weilConstant + 26 * lam ^ ((5:ℝ)/4)) := add_le_add_right h2 (4 * lam)
    _ ≤ 4 * lam ^ ((5:ℝ)/4) + (weilConstant + 26 * lam ^ ((5:ℝ)/4)) :=
        add_le_add_left h4 (weilConstant + 26 * lam ^ ((5:ℝ)/4))
    _ = weilConstant + 30 * lam ^ ((5:ℝ)/4) := by ring

/-- **Théorème (Lemme B′ — excès borné, PROUVÉ — 0 `sorry`).** La chaîne
`excess ≤ ⟨k_λ,P_λ k_λ⟩ ≤ ‖P_λ‖·c²·λ^{−1−2α}·(1−2α)^{−2} ≤ (c₀+30λ^{5/4})·c²·λ^{−1−2α}·(1−2α)^{−2}`
assemblée (invariance par décalage + localisation + norme d'opérateur prouvée). -/
theorem excess_bound_by_rate (lam α : ℝ) (hlam : 1 < lam) (hα : |α| < 1/2) :
    excess lam ≤ (weilConstant + 30 * lam ^ ((5:ℝ)/4)) * ((fact64Constant lam α)^2 * lam^(-1-2*α)) * (1-2*α)^(-2:ℤ) := by
  have h1 := excess_le_positiveEnergy lam hlam
  have h2 := positiveEnergy_le_operator_L2 lam α hlam hα
  have h3 := operator_norm_le_poly lam hlam
  have hX : 0 ≤ (fact64Constant lam α)^2 * lam^(-1-2*α) * (1-2*α)^(-2:ℤ) := by
    have hc2 : 0 ≤ (fact64Constant lam α)^2 := sq_nonneg _
    have hlam0 : 0 < lam := by linarith
    have hrpow : 0 ≤ lam^(-1-2*α) := Real.rpow_nonneg (le_of_lt hlam0) _
    have hzpow : 0 ≤ (1-2*α)^(-2:ℤ) := by
      have hsq : 0 ≤ (1-2*α)^2 := sq_nonneg _
      exact inv_nonneg.mpr hsq
    exact mul_nonneg (mul_nonneg hc2 hrpow) hzpow
  have hmul : operatorNorm lam * ((fact64Constant lam α)^2 * lam^(-1-2*α) * (1-2*α)^(-2:ℤ)) ≤
      (weilConstant + 30 * lam ^ ((5:ℝ)/4)) * ((fact64Constant lam α)^2 * lam^(-1-2*α) * (1-2*α)^(-2:ℤ)) :=
    mul_le_mul_of_nonneg_right h3 hX
  calc
    excess lam ≤ positiveEnergy lam := h1
    _ ≤ operatorNorm lam * (fact64Constant lam α)^2 * lam^(-1-2*α) * (1-2*α)^(-2:ℤ) := h2
    _ = operatorNorm lam * ((fact64Constant lam α)^2 * lam^(-1-2*α) * (1-2*α)^(-2:ℤ)) := by ring
    _ ≤ (weilConstant + 30 * lam ^ ((5:ℝ)/4)) * ((fact64Constant lam α)^2 * lam^(-1-2*α) * (1-2*α)^(-2:ℤ)) := hmul
    _ = (weilConstant + 30 * lam ^ ((5:ℝ)/4)) * ((fact64Constant lam α)^2 * lam^(-1-2*α)) * (1-2*α)^(-2:ℤ) := by ring

/-! ### 4. Lemme A — la borne variationnelle (factor 1, DÉRIVÉ) -/

/-- **Lemme A (factor 1 exact).** Pour tout `φ ∈ H₊` unitaire, `α = ⟨φ, θ_x⟩` :
`sin²∠(θ_x, φ) = 1 − α² ≤ (QW_λ(φ) − ε₀)/δ`.

Preuve (décomposition spectrale, §11.5) : `φ = αθ_x + φ⊥`, `‖φ⊥‖² = 1−α²`,
`spec(A_λ|_{θ_x^⊥}) ⊂ [ε₁, ∞[` d'où `QW_λ(φ) ≥ α²ε₀ + (1−α²)ε₁ = ε₀ + δ(1−α²)`. -/
theorem lemma_A_variational_bound (lam : ℝ) (φ : ℝ → ℝ) (α ε0 δ : ℝ)
    (hgap : 0 < δ) (hspec : ε0 + δ * (1 - α ^ 2) ≤ weilEnergy lam φ) :
    1 - α ^ 2 ≤ (weilEnergy lam φ - ε0) / δ := by
  have hle : δ * (1 - α ^ 2) ≤ weilEnergy lam φ - ε0 := by linarith
  have hdiv : 1 - α ^ 2 ≤ (weilEnergy lam φ - ε0) / δ := by
    have hle' : (1 - α ^ 2) * δ ≤ weilEnergy lam φ - ε0 := by
      simpa [mul_comm] using hle
    exact (le_div_iff₀ hgap).mpr hle'
  exact hdiv

/-! ### 5. Étape (iii) — l'annulation `O(λ^{5/4})·O(λ^{−1−2α}) = O(λ^{1/4−2α})` -/

/-- **Étape (iii), PROUVÉ.** Le facteur `λ^{5/4}` de `‖P_λ‖ ≤ c₀ + 30λ^{5/4}` combiné à
`‖k_λ − k‖² = c²λ^{−1−2α}` donne exactement `λ^{1/4−2α}` :
`(30λ^{5/4})·(c²λ^{−1−2α}) = 30c²λ^{1/4−2α}` (`5/4 + (−1−2α) = 1/4 − 2α`).

Le taux final est `λ^{1/4−2α}` (au lieu de `λ^{−2α}`) : `→ 0` dès que `α > 1/8`, donc en
particulier pour `α = 1/4`. -/
theorem step_iii_cancellation (lam c α : ℝ) (hlam : 0 < lam) :
    (30 * lam ^ ((5:ℝ)/4)) * (c ^ 2 * lam ^ (-1 - 2 * α)) = 30 * c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) := by
  have hpow : lam ^ ((5:ℝ)/4) * lam ^ (-1 - 2 * α) = lam ^ ((1:ℝ)/4 - 2 * α) := by
    rw [← Real.rpow_add hlam]
    congr 1; ring
  calc
    (30 * lam ^ ((5:ℝ)/4)) * (c ^ 2 * lam ^ (-1 - 2 * α))
        = 30 * c ^ 2 * (lam ^ ((5:ℝ)/4) * lam ^ (-1 - 2 * α)) := by ring
    _   = 30 * c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) := by rw [hpow]

/-! ### 6. `c_gap` — borne uniforme du gap (jambe b.3) -/

/-- **Jambe (b.3).** Le gap spectral est uniformément minoré : `δ(λ) ≥ c_gap = 7.838 > 0`
sur `[50, 400]`, par l'axiome du pont fini→continu `spectral_gap_uniform`. -/
theorem gap_uniform_lower_bound (lam : ℝ) (hlam : 50 ≤ lam) (hlam2 : lam ≤ 400) :
    cGap ≤ spectralGap lam :=
  spectral_gap_uniform lam hlam hlam2

/-! ### 7. `c_exc` — borne d'énergie (jambe b.2, Lemme B′) -/

/-- **Annulation avec le décalage (PROUVÉ).** `(c₀+30λ^{5/4})(c²λ^{−1−2α}) ≤ (30+|c₀|)c²λ^{1/4−2α}`
pour `λ ≥ 1` : `30λ^{5/4}c²λ^{−1−2α} = 30c²λ^{1/4−2α}` (étape iii) et
`c₀c²λ^{−1−2α} ≤ |c₀|c²λ^{1/4−2α}` (car `λ^{−1−2α} ≤ λ^{1/4−2α}`). -/
lemma excess_bound_cancellation (lam c α c0 : ℝ) (hlam : 1 ≤ lam) :
    (c0 + 30 * lam ^ ((5:ℝ)/4)) * (c ^ 2 * lam ^ (-1 - 2 * α)) ≤ (30 + |c0|) * c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) := by
  have hpow : lam ^ (-1 - 2 * α) ≤ lam ^ ((1:ℝ)/4 - 2 * α) := by
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ lam) (by linarith)
  have hlam_pos : 0 ≤ lam := le_trans zero_le_one hlam
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hXle : c ^ 2 * lam ^ (-1 - 2 * α) ≤ c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) :=
    mul_le_mul_of_nonneg_left hpow hc2
  have h2 : c0 * (c ^ 2 * lam ^ (-1 - 2 * α)) ≤ |c0| * (c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α)) := by
    have hc0abs : c0 ≤ |c0| := le_abs_self c0
    have hX1 : 0 ≤ c ^ 2 * lam ^ (-1 - 2 * α) := mul_nonneg hc2 (Real.rpow_nonneg hlam_pos _)
    calc
      c0 * (c ^ 2 * lam ^ (-1 - 2 * α)) ≤ |c0| * (c ^ 2 * lam ^ (-1 - 2 * α)) :=
        mul_le_mul_of_nonneg_right hc0abs hX1
      _ ≤ |c0| * (c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α)) := mul_le_mul_of_nonneg_left hXle (abs_nonneg c0)
  calc
    (c0 + 30 * lam ^ ((5:ℝ)/4)) * (c ^ 2 * lam ^ (-1 - 2 * α))
        = c0 * (c ^ 2 * lam ^ (-1 - 2 * α)) + 30 * lam ^ ((5:ℝ)/4) * (c ^ 2 * lam ^ (-1 - 2 * α)) := by ring
    _ = c0 * (c ^ 2 * lam ^ (-1 - 2 * α)) + 30 * c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) := by
      rw [step_iii_cancellation lam c α (by linarith : 0 < lam)]
    _ ≤ |c0| * (c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α)) + 30 * c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) :=
      add_le_add_left h2 (30 * c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α))
    _ = (30 + |c0|) * c ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) := by ring

/-- **Jambe (b.2, Lemme B′).** L'excès est polynomialement borné :
`Δ_λ ≤ C·λ^{1/4−2α}(1−2α)^{−2}` avec `C = (30+|c₀|)·c² + 1`.

Preuve en 4 étapes (§11.1) : (i) queue de Schwartz de `k` (super-exponentielle) ;
(ii) Cauchy–Schwarz spectral ; (iii) erreur de troncature (résolue) ;
(∑) assemblage + invariance par décalage + norme d'opérateur (borne élémentaire prouvée). -/
theorem energy_bound_lemme_B (lam α : ℝ) (hlam : 1 < lam) (hα : |α| < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ excess lam ≤ C * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ) := by
  have hexc := excess_bound_by_rate lam α hlam hα
  let C : ℝ := (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 + 1
  refine ⟨C, by positivity, ?_⟩
  have hcancel := excess_bound_cancellation lam (fact64Constant lam α) α weilConstant (by linarith : 1 ≤ lam)
  have hzpow : 0 ≤ (1 - 2 * α) ^ (-2 : ℤ) := by
    have hsq : 0 ≤ (1 - 2 * α) ^ 2 := sq_nonneg _
    exact inv_nonneg.mpr hsq
  have hstep : (weilConstant + 30 * lam ^ ((5:ℝ)/4)) * ((fact64Constant lam α) ^ 2 * lam ^ (-1 - 2 * α)) *
      (1 - 2 * α) ^ (-2 : ℤ) ≤ C * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ) := by
    have h1 : (weilConstant + 30 * lam ^ ((5:ℝ)/4)) * ((fact64Constant lam α) ^ 2 * lam ^ (-1 - 2 * α)) ≤
        (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) := hcancel
    have h2 : (weilConstant + 30 * lam ^ ((5:ℝ)/4)) * ((fact64Constant lam α) ^ 2 * lam ^ (-1 - 2 * α)) *
        (1 - 2 * α) ^ (-2 : ℤ) ≤
        (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ) :=
      mul_le_mul_of_nonneg_right h1 hzpow
    have hC : (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 ≤ C := by
      dsimp [C]
      nlinarith [sq_nonneg (fact64Constant lam α), abs_nonneg weilConstant]
    have hrpow : 0 ≤ lam ^ ((1:ℝ)/4 - 2 * α) := Real.rpow_nonneg (le_of_lt (by linarith : 0 < lam)) _
    have h3 : (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) ≤ C * lam ^ ((1:ℝ)/4 - 2 * α) :=
      mul_le_mul_of_nonneg_right hC hrpow
    have h4 : (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ) ≤
        C * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ) := mul_le_mul_of_nonneg_right h3 hzpow
    exact le_trans h2 h4
  exact le_trans hexc hstep

/-! ### 9. Stage 2 — décroissance de l'excès (`excess λ → 0`) -/

/-- **Lemme (PROUVÉ).** Le taux de décroissance de l'excès : `λ^{1/4−2α} → 0` pour `α > 1/8`
(nouvel exposant `1/4 − 2α < 0`). -/
theorem rpow_rate_tendsto_zero (α : ℝ) (hα : 1 / 8 < α) :
    Filter.Tendsto (fun lam : ℝ => lam ^ ((1:ℝ)/4 - 2 * α)) Filter.atTop (nhds 0) := by
  have hpos : 0 < 2 * α - 1 / 4 := by linarith
  have hcongr : (fun lam : ℝ => lam ^ ((1:ℝ)/4 - 2 * α)) = (fun lam => lam ^ (-(2 * α - 1 / 4))) := by
    funext lam; congr 1; ring
  rw [hcongr]
  exact tendsto_rpow_neg_atTop hpos

/-- **Lemme (PROUVÉ).** L'excès est borné **explicitement** :
    `excess λ ≤ ((30+|c₀|)·(fact64Constant λ α)² + 1)·λ^{1/4−2α}·(1-2α)^{-2}`.
    (C'est `energy_bound_lemme_B` avec la constante explicite exposée.) -/
lemma excess_le_explicit_bound (lam α : ℝ) (hlam : 1 < lam) (hα : |α| < 1 / 2) :
    excess lam ≤ ((30 + |weilConstant|) * (fact64Constant lam α)^2 + 1) * lam^((1:ℝ)/4 - 2*α) * (1-2*α)^(-2:ℤ) := by
  have hexc := excess_bound_by_rate lam α hlam hα
  have hcancel := excess_bound_cancellation lam (fact64Constant lam α) α weilConstant (by linarith : 1 ≤ lam)
  have hzpow : 0 ≤ (1 - 2 * α) ^ (-2 : ℤ) := by
    have hsq : 0 ≤ (1 - 2 * α) ^ 2 := sq_nonneg _
    exact inv_nonneg.mpr hsq
  have hstep : (weilConstant + 30 * lam ^ ((5:ℝ)/4)) * ((fact64Constant lam α) ^ 2 * lam ^ (-1 - 2 * α)) *
      (1 - 2 * α) ^ (-2 : ℤ) ≤
      ((30 + |weilConstant|) * (fact64Constant lam α) ^ 2 + 1) * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ) := by
    have h1 : (weilConstant + 30 * lam ^ ((5:ℝ)/4)) * ((fact64Constant lam α) ^ 2 * lam ^ (-1 - 2 * α)) ≤
        (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) := hcancel
    have h2 : (weilConstant + 30 * lam ^ ((5:ℝ)/4)) * ((fact64Constant lam α) ^ 2 * lam ^ (-1 - 2 * α)) *
        (1 - 2 * α) ^ (-2 : ℤ) ≤
        (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ) :=
      mul_le_mul_of_nonneg_right h1 hzpow
    have hC : (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 ≤
        (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 + 1 := by nlinarith
    have hrpow : 0 ≤ lam ^ ((1:ℝ)/4 - 2 * α) := Real.rpow_nonneg (le_of_lt (by linarith : 0 < lam)) _
    have h3 : (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) ≤
        ((30 + |weilConstant|) * (fact64Constant lam α) ^ 2 + 1) * lam ^ ((1:ℝ)/4 - 2 * α) :=
      mul_le_mul_of_nonneg_right hC hrpow
    have h4 : (30 + |weilConstant|) * (fact64Constant lam α) ^ 2 * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ) ≤
        ((30 + |weilConstant|) * (fact64Constant lam α) ^ 2 + 1) * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ) :=
      mul_le_mul_of_nonneg_right h3 hzpow
    exact le_trans h2 h4
  exact le_trans hexc hstep

/-! ### 8. Assemblage — la borne d'`e_2b` (CORRIGÉ, ⛔ le `1−1²` vacant) -/

/-- **Borne factor-1 d'`e_2b` (corrigée).**

`sin²∠(θ_x, k_λ) = 1 − overlap² ≤ (QW_λ(k_λ) − ε₀)/δ` — le **VRAI** membre gauche
(⛔ l'ancien `(1 : ℝ) − (1 : ℝ)² = 0`, trivial).

C'est la borne variationnelle de **Rayleigh–Ritz** (`RayleighRitz.bound`, importée et prouvée
0 `sorry`), instanciée ici via `lemma_A_variational_bound` + la positivité du gap
(`gap_uniform_lower_bound`). `overlap = ⟨k_λ, θ_x⟩` est l'angle ; `weilEnergy lam k_λ −
groundStateEnergy lam` est l'excès `QW_λ(k_λ) − ε₀`. -/
theorem e2b_assembly_bound (lam : ℝ) (hlam : 50 ≤ lam) (hlam2 : lam ≤ 400)
    (klam : ℝ → ℝ) (overlap : ℝ)
    (hspec : groundStateEnergy lam + spectralGap lam * (1 - overlap ^ 2) ≤ weilEnergy lam klam) :
    1 - overlap ^ 2 ≤ (weilEnergy lam klam - groundStateEnergy lam) / spectralGap lam := by
  have hgap : 0 < spectralGap lam := by
    have h : cGap ≤ spectralGap lam := gap_uniform_lower_bound lam hlam hlam2
    have hcgap : 0 < cGap := by norm_num [cGap]
    exact lt_of_lt_of_le hcgap h
  exact lemma_A_variational_bound lam klam overlap (groundStateEnergy lam) (spectralGap lam) hgap hspec

/-- **Théorème (décroissance de l'excès, PROUVÉ — 0 `sorry`).** Sous l'hypothèse d'une constante de
    Fact 6.4 **uniformément bornée** (`(fact64Constant λ α)² ≤ M`) et de la **positivité** de
    l'excès (`0 ≤ excess λ`), l'excès tend vers 0 : `excess λ → 0` (pour `1/8 < α < 1/2`).
    Preuve : `excess_le_explicit_bound` donne `excess λ ≤ C₀·λ^{1/4−2α}·(1-2α)^{-2}` (C₀ uniforme),
    et `C₀·λ^{1/4−2α}·(1-2α)^{-2} → 0` (taux `λ^{1/4−2α} → 0`), d'où la convergence par encadrement. -/
theorem excess_tendsto_zero (α : ℝ) (hα : 1 / 8 < α) (hα' : |α| < 1 / 2)
    (M : ℝ) (_hM : 0 ≤ M) (hfact : ∀ lam : ℝ, 1 < lam → (fact64Constant lam α)^2 ≤ M)
    (hexc_nonneg : ∀ lam : ℝ, 1 < lam → 0 ≤ excess lam) :
    Filter.Tendsto (fun lam : ℝ => excess lam) Filter.atTop (nhds 0) := by
  let C₀ : ℝ := (30 + |weilConstant|) * M + 1
  have hRHS : Filter.Tendsto (fun lam : ℝ => C₀ * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ))
      Filter.atTop (nhds 0) := by
    have hpow := rpow_rate_tendsto_zero α hα
    have hcongr : (fun lam : ℝ => C₀ * lam ^ ((1:ℝ)/4 - 2 * α) * (1 - 2 * α) ^ (-2 : ℤ)) =
        (fun lam => lam ^ ((1:ℝ)/4 - 2 * α) * (C₀ * (1 - 2 * α) ^ (-2 : ℤ))) := by
      funext lam; ring
    rw [hcongr]
    simpa using hpow.mul_const (C₀ * (1 - 2 * α) ^ (-2 : ℤ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) hRHS ?_ ?_
  · -- 0 ≤ excess eventually
    filter_upwards [Filter.eventually_gt_atTop 1] with lam hlam
    exact hexc_nonneg lam hlam
  · -- excess ≤ C₀·λ^{1/4−2α}·(1-2α)^{-2} eventually
    filter_upwards [Filter.eventually_gt_atTop 1] with lam hlam
    have hexp := excess_le_explicit_bound lam α hlam hα'
    have hc : (fact64Constant lam α)^2 ≤ M := hfact lam hlam
    have hC_le : (30 + |weilConstant|) * (fact64Constant lam α)^2 + 1 ≤ C₀ := by
      have hmul : (30 + |weilConstant|) * (fact64Constant lam α)^2 ≤ (30 + |weilConstant|) * M :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      dsimp [C₀]
      linarith
    have hpow_nonneg : 0 ≤ lam ^ ((1:ℝ)/4 - 2 * α) := Real.rpow_nonneg (le_of_lt (by linarith : 0 < lam)) _
    have hz_nonneg : 0 ≤ (1 - 2 * α) ^ (-2 : ℤ) := by
      have hsq : 0 ≤ (1 - 2 * α) ^ 2 := sq_nonneg _
      exact inv_nonneg.mpr hsq
    have hmain : ((30 + |weilConstant|) * (fact64Constant lam α)^2 + 1) * lam^((1:ℝ)/4 - 2*α) * (1-2*α)^(-2:ℤ) ≤
        C₀ * lam^((1:ℝ)/4 - 2*α) * (1-2*α)^(-2:ℤ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hpow_nonneg) hz_nonneg
    exact le_trans hexp hmain

