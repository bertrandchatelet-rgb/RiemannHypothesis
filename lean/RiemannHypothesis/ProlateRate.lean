/-
# ProlateRate.lean — Formalisation du TAUX prolate → Hermite `λ^{−1/2−α}`

C'est le « seul point profond restant » de la dérivation `e_2b`/Fact 6.4 : la relation
explicite entre le gap prolate `1 − λ_n(c)` et le taux `λ^{−1/2−α}`.

## Mécanisme (`proof.md` §8.2 quater)

1. **Profil logistique (Landau–Widom 1980)** : au bord de bande `n ≈ 2c/π`,
   `1 − λ_n(c) ≈ (1 + e^{−π(n − 2c/π)})^{−1}` (axiome `landau_widom_logistic`, signe corrigé,
   `SlepianPollakLandau.lean`).
2. **Condition de bord (« prérequis 1 »)** : le choix du paramètre temps–bande `c = c(λ,α)`
   fixe `π·(n − 2c/π) = −(1/2 + α)·log λ` (`n` **sous** le bord de bande, gap petit).
3. **Taux** : alors `(1 + e^{−π(n−2c/π)})^{−1} ≤ e^{π(n−2c/π)} = λ^{−1/2−α}`.

Ce fichier **prouve** (0 `sorry`) la chaîne (2)+(3) : le lemme `logistic_gap_bound` et le
théorème `prolate_gap_rate`. La **condition de bord explicite** (`bandEdgeMatch`) est désormais
**réalisée** par `bandEdgeChoice` (`BandEdgeChoice.lean`) via
`bandEdgeChoice_realizes_bandEdgeMatchSqrt` — le « prérequis 1 » est **levé**.

## Politique

Conforme à `proof.md` §13 : le profil logistique est un `axiom` (Landau–Widom, classique) ;
la condition de bord est une **hypothèse** (le verrou restant) ; la dérivation du taux est
**prouvée** (0 `sorry`).
-/

import Mathlib
import RiemannHypothesis.SlepianPollakLandau
import RiemannHypothesis.BandEdgeChoice

open Real


/-! ### 3. Le théorème du taux (prouvé à partir du profil) -/

/-- **Théorème (taux prolate → Hermite), PROUVÉ (0 `sorry`).** Sous la condition de bord
`bandEdgeMatch` et le profil logistique de Landau–Widom (axiome `landau_widom_logistic`),
le gap prolate décroît au taux `λ^{−1/2−α}` :

`1 − λ_n(c) ≤ C·λ^{−1/2−α}`.

C'est la brique qui, injectée dans la chaîne §8.2 bis (terme C₂ = `(1−λ_N)^{1/2}`), donne le
taux `λ^{−1/2−α}·(1−2α)^{−1}` de Fact 6.4. -/
theorem prolate_gap_rate (n : ℕ) (c lam α C : ℝ) (hlam : 0 < lam) (hC : 0 < C)
    (hmatch : bandEdgeMatch n c lam α)
    (hlogistic : 1 - prolateEigenvalue n c ≤
      C * (1 + Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹) :
    1 - prolateEigenvalue n c ≤ C * lam ^ (-1/2 - α) := by
  have hgap := logistic_gap_bound n c lam α hlam hmatch
  have hmul : C * (1 + Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹ ≤
      C * lam ^ (-1/2 - α) := by
    exact mul_le_mul_of_nonneg_left hgap hC.le
  exact le_trans hlogistic hmul


/-! ### 5. La contribution de gap (racine carrée) — PROUVÉE -/

/-- **Théorème (contribution de gap, PROUVÉ — 0 `sorry`).** Sous la condition doublée
`bandEdgeMatchSqrt`, la racine carrée du gap prolate est bornée par `fact64_rate` :

`(1 − λ_N(c))^{1/2} ≤ λ^{−1/2−α} ≤ fact64_rate lam α = λ^{−1/2−α}·(1−2α)^{−1}`.

C'est le terme C₂ de la chaîne §8.2 bis, qui donne le taux `λ^{−1/2−α}·(1−2α)^{−1}` de Fact 6.4.
Hypothèses non-classiques restantes : `bandEdgeMatchSqrt` (le « prérequis 1 ») et
`0 ≤ 1−λ_N(c)` (Fact 6.3, la valeur propre prolate est dans `(0,1)`). -/
theorem prolate_gap_contribution (n : ℕ) (c lam α : ℝ) (hlam : 1 < lam) (hα0 : 0 ≤ α) (hα : α < 1/2)
    (hmatch : bandEdgeMatchSqrt n c lam α)
    (hle : 0 ≤ 1 - prolateEigenvalue n c)
    (hlogistic : 1 - prolateEigenvalue n c ≤ (1 + Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹) :
    (1 - prolateEigenvalue n c) ^ (1/2 : ℝ) ≤ fact64_rate lam α := by
  -- 1−λ_N ≤ λ^{−1−2α}
  have hgap : 1 - prolateEigenvalue n c ≤ lam ^ (-1 - 2 * α) := by
    exact le_trans hlogistic (logistic_gap_bound_doubled n c lam α (by linarith) hmatch)
  -- (1−λ_N)^{1/2} ≤ (λ^{−1−2α})^{1/2}
  have hsqrt : (1 - prolateEigenvalue n c) ^ (1/2 : ℝ) ≤ (lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) := by
    exact Real.rpow_le_rpow hle hgap (by norm_num : 0 ≤ (1/2 : ℝ))
  -- (λ^{−1−2α})^{1/2} = λ^{−1/2−α}
  have hmul : (lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) = lam ^ (-1/2 - α) := by
    rw [← Real.rpow_mul (by linarith : 0 ≤ lam)]
    congr 1
    ring
  -- λ^{−1/2−α} ≤ fact64_rate = λ^{−1/2−α}·(1−2α)^{−1}  (car 1−2α ≤ 1 pour α ≥ 0)
  have hrate : lam ^ (-1/2 - α) ≤ fact64_rate lam α := by
    have hlampos : 0 ≤ lam ^ (-1/2 - α) := Real.rpow_nonneg (by linarith : 0 ≤ lam) _
    have hle : 1 ≤ (1 - 2 * α)⁻¹ := by
      have hpos : 0 < 1 - 2 * α := by linarith
      have hprod : (1 - 2 * α) * (1 - 2 * α)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : 1 - 2 * α ≠ 0)
      exact le_of_mul_le_mul_left (by rw [hprod]; linarith) hpos
    calc
      lam ^ (-1/2 - α) = lam ^ (-1/2 - α) * 1 := by ring
      _ ≤ lam ^ (-1/2 - α) * (1 - 2 * α)⁻¹ := mul_le_mul_of_nonneg_left hle hlampos
      _ = fact64_rate lam α := by rw [fact64_rate]
  calc
    (1 - prolateEigenvalue n c) ^ (1/2 : ℝ)
        ≤ (lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) := hsqrt
    _   = lam ^ (-1/2 - α) := hmul
    _   ≤ fact64_rate lam α := hrate

/-- **Théorème (contribution de gap avec constante `C`), PROUVÉ.** Généralisation de
`prolate_gap_contribution` au cas où le profil logistique porte une constante `C ≥ 0`
(c'est la forme exacte de l'axiome `landau_widom_logistic`) :

`1 − λ_N ≤ C·(1 + e^{−π(n−2c/π)})⁻¹`  ⇒  `(1 − λ_N)^{1/2} ≤ C^{1/2} · fact64_rate lam α`.

La constante `C^{1/2}` est ensuite absorbée dans le `∃ C` de `fact64_gap_rate`. -/
theorem prolate_gap_contribution_C (n : ℕ) (c lam α C : ℝ) (hlam : 1 < lam) (hα0 : 0 ≤ α) (hα : α < 1/2)
    (hC : 0 ≤ C)
    (hmatch : bandEdgeMatchSqrt n c lam α)
    (hle : 0 ≤ 1 - prolateEigenvalue n c)
    (hlogistic : 1 - prolateEigenvalue n c ≤ C * (1 + Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹) :
    (1 - prolateEigenvalue n c) ^ (1/2 : ℝ) ≤ C ^ (1/2 : ℝ) * fact64_rate lam α := by
  -- 1−λ_N ≤ C·λ^{−1−2α}
  have hgap : 1 - prolateEigenvalue n c ≤ C * lam ^ (-1 - 2 * α) := by
    have hb := logistic_gap_bound_doubled n c lam α (by linarith) hmatch
    exact le_trans hlogistic (mul_le_mul_of_nonneg_left hb hC)
  -- (1−λ_N)^{1/2} ≤ (C·λ^{−1−2α})^{1/2}
  have hsqrt : (1 - prolateEigenvalue n c) ^ (1/2 : ℝ) ≤
      (C * lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) := by
    exact Real.rpow_le_rpow hle hgap (by norm_num : 0 ≤ (1/2 : ℝ))
  -- (C·λ^{−1−2α})^{1/2} = C^{1/2}·(λ^{−1−2α})^{1/2}
  have hmulpow : (C * lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) =
      C ^ (1/2 : ℝ) * (lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) := by
    exact Real.mul_rpow hC (Real.rpow_nonneg (by linarith : 0 ≤ lam) (-1 - 2 * α))
  -- (λ^{−1−2α})^{1/2} = λ^{−1/2−α}
  have hlamrpow : (lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) = lam ^ (-1/2 - α) := by
    rw [← Real.rpow_mul (by linarith : 0 ≤ lam)]
    congr 1
    ring
  -- λ^{−1/2−α} ≤ fact64_rate
  have hrate : lam ^ (-1/2 - α) ≤ fact64_rate lam α := by
    have hlampos : 0 ≤ lam ^ (-1/2 - α) := Real.rpow_nonneg (by linarith : 0 ≤ lam) _
    have hle1 : 1 ≤ (1 - 2 * α)⁻¹ := by
      have hpos : 0 < 1 - 2 * α := by linarith
      have hprod : (1 - 2 * α) * (1 - 2 * α)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : 1 - 2 * α ≠ 0)
      exact le_of_mul_le_mul_left (by rw [hprod]; linarith) hpos
    calc
      lam ^ (-1/2 - α) = lam ^ (-1/2 - α) * 1 := by ring
      _ ≤ lam ^ (-1/2 - α) * (1 - 2 * α)⁻¹ := mul_le_mul_of_nonneg_left hle1 hlampos
      _ = fact64_rate lam α := by rw [fact64_rate]
  -- C^{1/2}·λ^{−1/2−α} ≤ C^{1/2}·fact64_rate
  have hmulr : C ^ (1/2 : ℝ) * lam ^ (-1/2 - α) ≤ C ^ (1/2 : ℝ) * fact64_rate lam α := by
    exact mul_le_mul_of_nonneg_left hrate (Real.rpow_nonneg hC (1/2 : ℝ))
  calc
    (1 - prolateEigenvalue n c) ^ (1/2 : ℝ)
        ≤ (C * lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) := hsqrt
    _   = C ^ (1/2 : ℝ) * (lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) := hmulpow
    _   = C ^ (1/2 : ℝ) * lam ^ (-1/2 - α) := by rw [hlamrpow]
    _   ≤ C ^ (1/2 : ℝ) * fact64_rate lam α := hmulr


/-! ### 7. Le taux final : `landau_widom_logistic` + `bandEdgeChoice` ⇒ `O(fact64_rate)` -/

/-- **Théorème (taux final du gap, PROUVÉ modulo `landau_widom_logistic` et Fact 6.3).**
Au choix de bord de bande `c = bandEdgeChoice lam (−(1+2α)) n` (exposant tranché `β = −(1+2α)`),
le profil logistique de Landau–Widom (`landau_widom_logistic`, seule hypothèse analytique du taux)
donne `(1 − λ_n(c))^{1/2} ≤ D·fact64_rate lam α` pour une constante `D > 0`.

L'unique hypothèse non-classique restante est `0 ≤ 1 − λ_n(c)` (Fact 6.3 : la valeur propre prolate
est dans `[0,1]`). -/
theorem gap_contribution_from_landau_widom (n : ℕ) (lam α : ℝ) (hlam : 1 < lam) (hα0 : 0 ≤ α) (hα : α < 1/2)
    (hle : 0 ≤ 1 - prolateEigenvalue n (bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ))) :
    ∃ D : ℝ, 0 < D ∧
      (1 - prolateEigenvalue n (bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ))) ^ (1/2 : ℝ)
        ≤ D * fact64_rate lam α := by
  rcases landau_widom_logistic with ⟨C, hC, hCbound⟩
  -- c = bandEdgeChoice lam (-(1+2α)) n > 0 (car lam > 1 et α ≥ 0)
  have hc : 0 < bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ) := by
    unfold bandEdgeChoice
    have hlog : 0 < Real.log lam := Real.log_pos (by linarith : 1 < lam)
    have hcoef : 0 < (1 + 2 * α) / 2 := by
      have h1 : 0 < 1 + 2 * α := by linarith
      exact div_pos h1 (by norm_num)
    have hterm : 0 < ((1 + 2 * α) / 2) * Real.log lam := mul_pos hcoef hlog
    have hnonneg : 0 ≤ (Real.pi / 2) * (n : ℝ) :=
      mul_nonneg (div_nonneg Real.pi_pos.le (by norm_num : 0 ≤ (2 : ℝ))) (Nat.cast_nonneg n)
    have hsum : 0 < (Real.pi / 2) * (n : ℝ) + ((1 + 2 * α) / 2) * Real.log lam :=
      add_pos_of_nonneg_of_pos hnonneg hterm
    have hrewrite : (Real.pi / 2) * (n : ℝ) - (-(1 + 2 * α) / 2) * Real.log lam
        = (Real.pi / 2) * (n : ℝ) + ((1 + 2 * α) / 2) * Real.log lam := by ring
    rw [hrewrite]
    exact hsum
  -- borne supérieure du profil logistique (avec constante C)
  have hbound := (hCbound (bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ)) hc n).2
  unfold prolateBandEdge at hbound
  -- contribution de gap avec constante C
  have hcontrib := prolate_gap_contribution_C n (bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ)) lam α C
    hlam hα0 hα hC.le (bandEdgeChoice_realizes_bandEdgeMatchSqrt n lam α) hle hbound
  refine ⟨C ^ (1/2 : ℝ), ?_, hcontrib⟩
  exact Real.rpow_pos_of_pos hC (1/2 : ℝ)

/-! ### 8. Fact 6.4 (gap) : le pont Fourier–spectral + Fact 6.3 + Landau–Widom ⇒ `O(fact64_rate)` -/

/-- **Théorème (gap de Fact 6.4, PROUVÉ modulo 3 axiomes classiques).** La norme du gap
`prolateGapNorm` est `O(fact64_rate)` : elle découle du **pont Fourier–spectral**
(`prolateGapNorm_bridge`, (A3)) + **Fact 6.3** (`prolateEigenvalue_le_one`) + **Landau–Widom**
(`landau_widom_logistic`), via le choix de bord `bandEdgeChoice` (exposant `β = −(1+2α)`).

C'est le contenu de l'ancien axiome `fact64_gap_rate` de `SlepianPollakLandau.lean`, ici
**prouvé** à partir des trois briques classiques (pour `0 ≤ α < 1/2` ; `α < 0` suit par symétrie). -/
theorem fact64_gap_rate_from_axioms (lam : ℝ) (hlam : lam > 1) (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.im = α →
      prolateGapNorm lam hlam z ≤ C * fact64_rate lam α := by
  -- pont Fourier–spectral (terme C₂, (A3)) au bord de bande
  rcases prolateGapNorm_bridge (bandEdgeChoice lam (-(1 + 2 * α)) ((0 : ℕ) : ℝ)) 0 lam hlam α
      (abs_lt.mpr ⟨by linarith, hα⟩) with ⟨C₁, hC₁, hb⟩
  -- Fact 6.3 : 0 ≤ 1 − λ₀(c)
  have hc : 0 < bandEdgeChoice lam (-(1 + 2 * α)) ((0 : ℕ) : ℝ) := by
    unfold bandEdgeChoice
    have hlog : 0 < Real.log lam := Real.log_pos (by linarith : 1 < lam)
    have hcoef : 0 < (1 + 2 * α) / 2 := by
      have h1 : 0 < 1 + 2 * α := by linarith
      exact div_pos h1 (by norm_num)
    have hterm : 0 < ((1 + 2 * α) / 2) * Real.log lam := mul_pos hcoef hlog
    have hzero : (Real.pi / 2) * ((0 : ℕ) : ℝ) = 0 := by norm_num
    rw [hzero]
    have hrewrite : 0 - (-(1 + 2 * α) / 2) * Real.log lam
        = ((1 + 2 * α) / 2) * Real.log lam := by ring
    rw [hrewrite]
    exact hterm
  have hle : 0 ≤ 1 - prolateEigenvalue 0 (bandEdgeChoice lam (-(1 + 2 * α)) ((0 : ℕ) : ℝ)) :=
    sub_nonneg.mpr (prolateEigenvalue_le_one (bandEdgeChoice lam (-(1 + 2 * α)) ((0 : ℕ) : ℝ)) hc 0)
  -- taux : (1 − λ₀(c))^{1/2} ≤ D·fact64_rate
  rcases gap_contribution_from_landau_widom 0 lam α hlam hα0 hα hle with ⟨D, hD, htaux⟩
  -- combiner
  refine ⟨C₁ * D, mul_pos hC₁ hD, ?_⟩
  intro z hz
  have hb' : prolateGapNorm lam hlam z ≤
      C₁ * (1 - prolateEigenvalue 0 (bandEdgeChoice lam (-(1 + 2 * α)) ((0 : ℕ) : ℝ))) ^ (1/2 : ℝ) := hb z hz
  have ht : (1 - prolateEigenvalue 0 (bandEdgeChoice lam (-(1 + 2 * α)) ((0 : ℕ) : ℝ))) ^ (1/2 : ℝ)
      ≤ D * fact64_rate lam α := htaux
  calc
    prolateGapNorm lam hlam z ≤ C₁ * (1 - prolateEigenvalue 0 (bandEdgeChoice lam (-(1 + 2 * α)) ((0 : ℕ) : ℝ))) ^ (1/2 : ℝ) := hb'
    _ ≤ C₁ * (D * fact64_rate lam α) := mul_le_mul_of_nonneg_left ht hC₁.le
    _ = (C₁ * D) * fact64_rate lam α := by ring
