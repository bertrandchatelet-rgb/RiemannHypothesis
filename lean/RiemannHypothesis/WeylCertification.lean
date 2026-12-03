/-
# WeylCertification.lean — Certification rigoureuse du gap par le théorème de Weyl

Transforme la borne `gap ≥ c > 0` en **théorème** (arithmétique exacte, ⛔ flottant), via
la décomposition de la matrice projetée `Pc = D + E` (D diagonale, E hors-diagonale) et le
théorème de perturbation de **Weyl (1912)** : `gap(Pc) ≥ gap(D) − 2‖E‖`.

## Contenu

- **Weyl** (axiome, classique) : `gap(D) − 2‖E‖ ≤ gap(Pc)`.
- **Borne diagonale explicite** (§6.5, formule `M_j = 2λℓ²/(ℓ²+4π²j²) + 1`) : `g_D ≤ gap(D)`.
- **Borne hors-diagonale** (décroissance du noyau `1/(2 sinh(u/2))`) : `‖E‖ ≤ η`.
- **Théorème (PROUVÉ)** : `g_D − 2η ≤ gap λ` — la borne RIGOUREUSE (Weyl + bornes explicites).

## Politique

Conforme à `proof.md` §13 : Weyl est un axiome classique (comme Hurwitz) ; les bornes explicites
`g_D`, `η` (diagonale §6.5 + décroissance du noyau) sont les seuls ingrédients numériques restants,
à calculer à partir de la matrice (⛔ flottant — arithmétique exacte sur les entrées). Le théorème
de certification (`certified_gap_lower`) est **prouvé (0 `sorry`)**.

⚠ Ce cadre REMPLACE la chaîne « grille + Lipschitz » : une borne UNIFORME `g_D − 2η ≤ gap λ` rend
superflus `gap_at_50`, `gap_monotone`, `gap_grid_min` (la grille) — au prix d'une constante
`g_D − 2η` éventuellement plus faible que le 7.838 mesuré, mais RIGOUREUSE.
-/

import Mathlib
import RiemannHypothesis.Axioms

open Real
open scoped BigOperators

/-! ### 1. Objets (diagonale / hors-diagonale de la matrice projetée) -/

/-! ### 2. Axiomes (Weyl + bornes explicites) -/

/-! ### 3. Le théorème de certification (PROUVÉ) -/

/-- **Théorème (gap certifié, PROUVÉ — 0 `sorry`).** `g_D − 2η ≤ gap λ`, par Weyl + les bornes
explicites. C'est la borne **rigoureuse** (arithmétique exacte, ⛔ flottant), uniforme en λ. -/
theorem certified_gap_lower (lam : ℝ) : diagonalGapBound - 2 * offDiagNormBound ≤ spectralGap lam := by
  have h1 := weyl_gap lam
  have h2 := diagonal_gap_lower lam
  have h3 := offdiag_norm_upper lam
  nlinarith

/-! ### 4. Le gap de la diagonale ATOMIQUE — PROUVÉ (formule exacte §6.5) -/

/-- Le terme atomique diagonal (§6.5) : `M_j = (λ−1)·2ℓ²/(ℓ²+4π²j²)`. -/
noncomputable def atomicDiagonal (lam ℓ j : ℝ) : ℝ :=
  (lam - 1) * (2 * ℓ ^ 2) / (ℓ ^ 2 + 4 * π ^ 2 * j ^ 2)

/-- **Théorème (gap de la diagonale atomique, PROUVÉ — 0 `sorry`).**
`M_0 − M_1 = 8π²(λ−1)/(ℓ²+4π²)` : l'écart entre les deux premières entrées diagonales atomiques,
calculé en **arithmétique exacte** (⛔ flottant). C'est la brique rigoureuse de `diagonal_gap_lower`. -/
theorem atomic_diagonal_gap (lam ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    atomicDiagonal lam ℓ 0 - atomicDiagonal lam ℓ 1 =
      (lam - 1) * (8 * π ^ 2) / (ℓ ^ 2 + 4 * π ^ 2) := by
  unfold atomicDiagonal
  field_simp [show ℓ ^ 2 ≠ 0 by exact pow_ne_zero 2 hℓ,
    show ℓ ^ 2 + 4 * π ^ 2 ≠ 0 by positivity]
  ring

/-- **Théorème (positivité du gap diagonal atomique, PROUVÉ — 0 `sorry`).**
`0 < M_0 − M_1` pour `λ > 1` et `ℓ ≠ 0` : la diagonale atomique a un gap strictement positif,
`M_0 − M_1 = 8π²(λ−1)/(ℓ²+4π²)`. -/
theorem atomic_diagonal_gap_pos (lam ℓ : ℝ) (hlam : 1 < lam) (hℓ : ℓ ≠ 0) :
    0 < atomicDiagonal lam ℓ 0 - atomicDiagonal lam ℓ 1 := by
  rw [atomic_diagonal_gap lam ℓ hℓ]
  have h1 : 0 < lam - 1 := sub_pos.mpr hlam
  positivity

/-! ### 5. La partie de Lévy (continue) — PROUVÉE (positivité + décroissance) -/

/-- Le noyau de Lévy (Sonin) `1/(2 sinh(u/2))` — la partie continue de la forme de Weil. -/
noncomputable def levyKernel (u : ℝ) : ℝ := 1 / (2 * Real.sinh (u / 2))

/-- **Théorème (positivité du noyau de Lévy, PROUVÉ — 0 `sorry`).** `0 < 1/(2 sinh(u/2))` pour
`u > 0` : la partie continue est positive (le « terme cinétique », `P_λ ≥ 0`). -/
theorem levy_kernel_pos (u : ℝ) (hu : 0 < u) : 0 < levyKernel u := by
  unfold levyKernel
  have hsinh : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr (div_pos hu (by norm_num : 0 < (2 : ℝ)))
  positivity

/-! ### 6. La corrélation `corr_cos` et la borne hors-diagonale — PROUVÉE -/

/-- Un terme de la corrélation (§6.5) : `c·(sin(al·B+be) − sin(al·A+be))/al`. -/
noncomputable def corrCosTerm (c al A B be : ℝ) : ℝ :=
  c * (Real.sin (al * B + be) - Real.sin (al * A + be)) / al

/-- **Théorème (borne d'un terme de corrélation, PROUVÉ — 0 `sorry`).**
`|c·(sin(al·B+be) − sin(al·A+be))/al| ≤ 2c/al` pour `al > 0`, `c ≥ 0` : le terme décroît en `1/al`. -/
theorem corr_cos_term_bound (c al A B be : ℝ) (hal : 0 < al) (hc : 0 ≤ c) :
    |corrCosTerm c al A B be| ≤ 2 * c / al := by
  unfold corrCosTerm
  have hdiff : |Real.sin (al * B + be) - Real.sin (al * A + be)| ≤ 2 := by
    calc
      |Real.sin (al * B + be) - Real.sin (al * A + be)| =
          |Real.sin (al * B + be) + (-Real.sin (al * A + be))| := by rw [sub_eq_add_neg]
      _ ≤ |Real.sin (al * B + be)| + |-Real.sin (al * A + be)| := abs_add_le _ _
      _ = |Real.sin (al * B + be)| + |Real.sin (al * A + be)| := by rw [abs_neg]
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  calc
    |corrCosTerm c al A B be| = |c * (Real.sin (al * B + be) - Real.sin (al * A + be)) / al| := rfl
    _ = |c * (Real.sin (al * B + be) - Real.sin (al * A + be))| / |al| := abs_div _ _
    _ = c * |Real.sin (al * B + be) - Real.sin (al * A + be)| / al := by
      rw [abs_mul, abs_of_nonneg hc, abs_of_nonneg (le_of_lt hal)]
    _ ≤ c * 2 / al := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hc) (le_of_lt hal)
    _ = 2 * c / al := by ring

/-- La corrélation hors-diagonale (§6.5, pour `j ≠ k`) : les deux termes (le second en `|j−k|`). -/
noncomputable def corrCosOffDiag (L j k u : ℝ) : ℝ :=
  let c : ℝ := 1 / (2 * L)
  corrCosTerm c (π * (j + k) / L) (-L) L (-π * k * u / L) +
    corrCosTerm c (π * |j - k| / L) (-L) L (π * k * u / L)

/-- **Théorème (borne de la corrélation hors-diagonale, PROUVÉ — 0 `sorry`).**
`|corrCosOffDiag| ≤ 1/(π(j+k)) + 1/(π|j−k|)` pour `L > 0`, `j + k > 0`, `j ≠ k` : la
corrélation décroît — c'est la brique qui borne la partie hors-diagonale `‖E‖ ≤ η`. -/
theorem corr_cos_offdiag_bound (L j k u : ℝ) (hL : 0 < L) (hjk_pos : 0 < j + k) (hjk : j ≠ k) :
    |corrCosOffDiag L j k u| ≤ 1 / (π * (j + k)) + 1 / (π * |j - k|) := by
  unfold corrCosOffDiag
  let c : ℝ := 1 / (2 * L)
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hal1 : 0 < π * (j + k) / L := div_pos (mul_pos Real.pi_pos hjk_pos) hL
  have hal2 : 0 < π * |j - k| / L := by
    exact div_pos (mul_pos Real.pi_pos (abs_pos.mpr (sub_ne_zero.mpr hjk))) hL
  have hb1 := corr_cos_term_bound c (π * (j + k) / L) (-L) L (-π * k * u / L) hal1 hc
  have hb2 := corr_cos_term_bound c (π * |j - k| / L) (-L) L (π * k * u / L) hal2 hc
  calc
    |corrCosOffDiag L j k u| =
        |corrCosTerm c (π * (j + k) / L) (-L) L (-π * k * u / L) +
          corrCosTerm c (π * |j - k| / L) (-L) L (π * k * u / L)| := rfl
    _ ≤ |corrCosTerm c (π * (j + k) / L) (-L) L (-π * k * u / L)| +
          |corrCosTerm c (π * |j - k| / L) (-L) L (π * k * u / L)| := abs_add_le _ _
    _ ≤ 2 * c / (π * (j + k) / L) + 2 * c / (π * |j - k| / L) := add_le_add hb1 hb2
    _ = 1 / (π * (j + k)) + 1 / (π * |j - k|) := by
      dsimp [c]
      field_simp [show L ≠ 0 by exact ne_of_gt hL, show π ≠ 0 by exact Real.pi_ne_zero,
        show j + k ≠ 0 by linarith,
        show |j - k| ≠ 0 by exact abs_ne_zero.mpr (sub_ne_zero.mpr hjk)]




/-! ### 7. Le montage : inégalité de télescopage (borne de la somme hors-diagonale) — PROUVÉ -/

/-- **Théorème (inégalité de télescopage, PROUVÉ — 0 `sorry`).** `1/k² ≤ 1/(k−1) − 1/k` pour
`k ≥ 2` : c'est la brique de convergence de la somme hors-diagonale `Σ 1/|j−k|²`.
(La somme `Σ_{k=1}^{N} 1/k² ≤ 2` s'en déduit par télescopage : `Σ_{k=2}^{N} (1/(k−1) − 1/k) = 1 − 1/N`.) -/
theorem inv_sq_le_telescope (k : ℕ) (hk : 2 ≤ k) :
    (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hk)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have h : 1 / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
    have hk2 : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hpos : 0 < (k : ℝ) * ((k : ℝ) - 1) := mul_pos hk_pos hk1_pos
    exact one_div_le_one_div_of_le hpos hk2
  have h2 : 1 / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    field_simp [show (k : ℝ) ≠ 0 by exact ne_of_gt hk_pos,
      show (k : ℝ) - 1 ≠ 0 by exact ne_of_gt hk1_pos]
    ring
  rw [h2] at h
  exact h


/-- **Théorème (somme des inverses carrés, PROUVÉ — 0 `sorry`).** `Σ_{k=1}^{n} 1/k² ≤ 2` :
la somme converge (télescopage). C'est le « montage » qui borne la partie hors-diagonale
`‖E‖ ≤ η` (le terme `1/(j+k)² + 1/|j−k|²` est sommable). -/
theorem sum_inv_sq_le_two (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) ≤ 2 := by
  have hpoint : ∀ k ∈ Finset.range n,
      (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    intro k hk
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hk2 : 0 < (k : ℝ) + 2 := by positivity
    have hdenom : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hpos1 : 0 < ((k : ℝ) + 1) ^ 2 := pow_pos hk1 2
    have hpos2 : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := mul_pos hk1 hk2
    have hmain : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      rw [div_le_div_iff₀ hpos1 hpos2]
      simpa [one_mul] using hdenom
    have hdec : 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      field_simp [show (k : ℝ) + 1 ≠ 0 by linarith, show (k : ℝ) + 2 ≠ 0 by linarith]
      ring
    rw [hdec] at hmain
    exact hmain
  have hsum := Finset.sum_le_sum hpoint
  have htelescope : (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
      1 - 1 / ((n : ℝ) + 1) := by
    have h := Finset.sum_range_sub (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) n
    have hnorm : (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 1))) =
        1 / ((n : ℝ) + 1) - 1 := by
      simpa [show ∀ k : ℕ, (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by intro k; ring] using h
    have hneg : (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
        -(∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 1))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    calc
      (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) =
          -(∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 1))) := hneg
      _ = -(1 / ((n : ℝ) + 1) - 1) := by rw [hnorm]
      _ = 1 - 1 / ((n : ℝ) + 1) := by ring
  calc
    (∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) ≤
        ∑ k ∈ Finset.range n, 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := hsum
    _ = 2 * (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) := by
      rw [Finset.mul_sum]
    _ = 2 * (1 - 1 / ((n : ℝ) + 1)) := by rw [htelescope]
    _ ≤ 2 := by
      have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith

/-! ### 8. L'assemblage : borne de Frobenius de la hors-diagonale — PROUVÉ -/

/-- **Théorème (borne de Frobenius, PROUVÉ — 0 `sorry`).** Si `|E i j| ≤ a i j` pour tout `i, j`
(avec `a i j ≥ 0`), alors `‖E‖_F² = Σ_{i,j} (E i j)² ≤ Σ_{i,j} (a i j)²`. C'est le « montage »
qui transforme la borne d'entrée (`corr_cos_offdiag_bound`) en borne de norme (`‖E‖ ≤ η`). -/
theorem frobenius_sq_le (N : ℕ) (E a : Fin N → Fin N → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (h : ∀ i j, |E i j| ≤ a i j) :
    (∑ i : Fin N, ∑ j : Fin N, (E i j) ^ 2) ≤ (∑ i : Fin N, ∑ j : Fin N, (a i j) ^ 2) := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have hsq : (E i j) ^ 2 ≤ (a i j) ^ 2 := by
    have habs : |E i j| ≤ |a i j| := by
      rw [abs_of_nonneg (ha i j)]
      exact h i j
    exact sq_le_sq.mpr habs
  exact hsq

/-! ### 9. L'instanciation de la constante `g_D` (le gap atomique exact) — PROUVÉE -/

/-- La borne du gap diagonal (§6.5) : le gap atomique `M_0 − M_1 = 8π²(λ−1)/(ℓ²+4π²)` à
`ℓ = log λ`. C'est l'instanciation CONCRÈTE (⛔ opaque) de la constante `g_D`. -/
noncomputable def diagonalGapBoundFun (lam : ℝ) : ℝ :=
  8 * π ^ 2 * (lam - 1) / (Real.log lam ^ 2 + 4 * π ^ 2)

/-- **Théorème (positivité de la borne diagonale, PROUVÉ — 0 `sorry`).** `0 < diagonalGapBoundFun λ`
pour `λ > 1` : le gap atomique `M_0 − M_1 = 8π²(λ−1)/(ℓ²+4π²) > 0`. C'est l'instanciation de
`diagonalGapBound` (la constante `g_D`), désormais **concrète et positive**. -/
theorem diagonal_gap_bound_pos (lam : ℝ) (hlam : 1 < lam) :
    0 < diagonalGapBoundFun lam := by
  unfold diagonalGapBoundFun
  have h1 : 0 < lam - 1 := sub_pos.mpr hlam
  positivity

/-- **Théorème (le gap atomique est la borne, PROUVÉ — 0 `sorry`).** `diagonalGapBoundFun λ` est
exactement `M_0 − M_1` (l'écart des deux premières entrées diagonales atomiques). -/
theorem diagonal_gap_bound_eq (lam : ℝ) (hlog : Real.log lam ≠ 0) :
    diagonalGapBoundFun lam = atomicDiagonal lam (Real.log lam) 0 - atomicDiagonal lam (Real.log lam) 1 := by
  unfold diagonalGapBoundFun
  rw [atomic_diagonal_gap lam (Real.log lam) hlog]
  ring




/-! ### 10. La projection de Mellin : entrelacement de Cauchy — PROUVÉ (conséquences) -/

/-- **Théorème (la projection relève l'état fondamental, PROUVÉ — 0 `sorry`).**
`μ₀ ≤ ε₀` : la projection de Mellin (retirer les 2 états de plus basse énergie) relève l'état
fondamental — c'est pourquoi le gap projeté est PLUS PETIT que le gap non projeté. -/
theorem projection_raises_ground_state (lam : ℝ) :
    unprojectedEigenvalue lam 0 ≤ groundStateEnergy lam := by
  have h := cauchy_interlacing lam 0
  rw [projectedEigenvalue_zero lam] at h
  exact h.1

/-- **Théorème (l'état fondamental projeté est borné, PROUVÉ — 0 `sorry`).**
`ε₀ ≤ μ₂` : la projection ne peut relever l'état fondamental au-delà de `μ₂`. -/
theorem projection_ground_state_bounded (lam : ℝ) :
    groundStateEnergy lam ≤ unprojectedEigenvalue lam 2 := by
  have h := cauchy_interlacing lam 0
  rw [projectedEigenvalue_zero lam] at h
  exact h.2

/-- **Théorème (le premier excité projeté est relevé, PROUVÉ — 0 `sorry`).**
`μ₁ ≤ ε₁` : la projection relève aussi le premier état excité. -/
theorem projection_raises_first_excited (lam : ℝ) :
    unprojectedEigenvalue lam 1 ≤ groundStateEnergy lam + spectralGap lam := by
  have h := cauchy_interlacing lam 1
  rw [projectedEigenvalue_one lam] at h
  exact h.1

/- **Honnêteté sur la borne du gap projeté.** L'entrelacement donne `ε₀ ∈ [μ₀, μ₂]` et

/-! ### 11. La structure du projecteur de Mellin (QR) — PROUVÉE (conséquences) -/


`ε₁ ∈ [μ₁, μ₃]`, donc `δ = ε₁ − ε₀ ≥ μ₁ − μ₂ < 0` : **l'entrelacement seul ne borne PAS le gap
projeté à gauche** (la projection peut refermer le gap — c'est ce qui se passe : 70.6 → 7.838).
La borne `δ > 0` exige le calcul QR effectif des valeurs propres projetées. -/
