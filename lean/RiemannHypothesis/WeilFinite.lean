/-
# WeilFinite.lean — le modèle FINI de la forme de Weil (Étape B)

Matrice de Weil **diagonale en base cos** (Lemme A), entrées (terme principal, forme close)
`M_j = (λ−1)·2ℓ²/(ℓ²+4π²j²)`, ℓ = log λ. Fournit symétrie + auto-adjonction + monotonie du gap.
Pendant numérique : `connes/excess_probe_b2.py`, `connes/check_e2b_weyl_scale.py`.
-/

import Mathlib
import RiemannHypothesis.RayleighRitz

open scoped RealInnerProductSpace
open Matrix

namespace WeilFinite

/-- Entrée diagonale (terme principal, forme close) : `M_j = (λ−1)·2ℓ²/(ℓ²+4π²j²)`. -/
noncomputable def weilEntry (lam ℓ : ℝ) (j : ℕ) : ℝ :=
  (lam - 1) * (2 * ℓ ^ 2) / (ℓ ^ 2 + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2)

/-- Matrice de Weil : diagonale en base cos (Lemme A), tronquée à `N` modes. -/
noncomputable def weilMatrix (lam ℓ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  diagonal (fun j : Fin N => weilEntry lam ℓ j)

/-- La matrice de Weil est symétrique (diagonale ⇒ symétrique). -/
theorem weilMatrix_isSymm (lam ℓ : ℝ) (N : ℕ) : (weilMatrix lam ℓ N).IsSymm := by
  unfold weilMatrix
  exact diagonal_transpose _

/-- La matrice de Weil est **auto-adjointe** (identité de forme bilinéaire) :
`(A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y)`. C'est l'entrée `hself` de `RayleighRitz.bound`. -/
theorem weilMatrix_dotProduct_selfAdjoint (lam ℓ : ℝ) (N : ℕ) (x y : Fin N → ℝ) :
    (weilMatrix lam ℓ N *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (weilMatrix lam ℓ N *ᵥ y) := by
  rw [dotProduct_comm]
  rw [← Matrix.dotProduct_transpose_mulVec (A := weilMatrix lam ℓ N) (x := x) (y := y)]
  rw [weilMatrix_isSymm lam ℓ N]

/-- Les entrées diagonales décroissent en `j` (gap croissant), pour `1 < lam` et `0 < ℓ`. -/
theorem weilEntry_antitone (lam ℓ : ℝ) (hlam : 1 < lam) (hℓ : 0 < ℓ) (j : ℕ) :
    weilEntry lam ℓ (j + 1) < weilEntry lam ℓ j := by
  unfold weilEntry
  have hnum : 0 < (lam - 1) * (2 * ℓ ^ 2) := by
    have h1 : 0 < lam - 1 := sub_pos.mpr hlam
    have h2 : 0 < 2 * ℓ ^ 2 := by
      have : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
      positivity
    positivity
  have hden_mono : ℓ ^ 2 + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 <
      ℓ ^ 2 + 4 * Real.pi ^ 2 * ((j : ℝ) + 1) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hsq : (j : ℝ) ^ 2 < ((j : ℝ) + 1) ^ 2 := by nlinarith [hnonneg]
    have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
    have hprod : 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 < 4 * Real.pi ^ 2 * ((j : ℝ) + 1) ^ 2 := by
      exact mul_lt_mul_of_pos_left hsq hpi
    nlinarith
  have hden_pos : 0 < ℓ ^ 2 + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 := by
    have : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
    positivity
  have hden_pos' : 0 < ℓ ^ 2 + 4 * Real.pi ^ 2 * ((j : ℝ) + 1) ^ 2 := by
    have : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
    positivity
  have hcast : (↑(j + 1) : ℝ) = (↑j : ℝ) + 1 := by norm_num
  rw [hcast]
  rw [div_lt_div_iff₀ hden_pos' hden_pos]
  exact mul_lt_mul_of_pos_left hden_mono hnum

/-- **Borne de Rayleigh–Ritz en forme `dotProduct` (modèle fini `Fin N → ℝ`).**

Version auto-contenue d'`RayleighRitz.bound` pour le produit scalaire `⬝ᵥ` (qui, sur
`EuclideanSpace ℝ (Fin N)`, coïncide avec `⟪·,·⟫` via `inner_eq_star_dotProduct` + `star_trivial`).
La preuve est **0 `sorry`, 0 `axiom`** — c'est la décomposition orthogonale + le min-max du gap. -/
theorem rayleigh_ritz_dotProduct (N : ℕ)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (hself : ∀ x y : Fin N → ℝ, (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y))
    (φ₀ u : Fin N → ℝ) (ε₀ ε₁ : ℝ)
    (hφ : A *ᵥ φ₀ = ε₀ • φ₀)
    (hφn : φ₀ ⬝ᵥ φ₀ = 1) (hun : u ⬝ᵥ u = 1)
    (hgap : ε₀ < ε₁)
    (hspec : ∀ v : Fin N → ℝ, v ⬝ᵥ φ₀ = 0 → ε₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    1 - (u ⬝ᵥ φ₀) ^ 2 ≤ ((u ⬝ᵥ (A *ᵥ u)) - ε₀) / (ε₁ - ε₀) := by
  let c : ℝ := u ⬝ᵥ φ₀
  let w : Fin N → ℝ := u - c • φ₀
  have hw_orth : w ⬝ᵥ φ₀ = 0 := by
    dsimp [w, c]
    simp [hφn]
  have hw_orth' : φ₀ ⬝ᵥ w = 0 := by
    rw [dotProduct_comm]
    exact hw_orth
  have hcross1 : φ₀ ⬝ᵥ (A *ᵥ w) = 0 := by
    rw [← hself φ₀ w]
    rw [hφ]
    simp [hw_orth']
  have hcross2 : w ⬝ᵥ (A *ᵥ φ₀) = 0 := by
    rw [hφ]
    simp [dotProduct_smul, hw_orth]
  have hdecomp : u = c • φ₀ + w := by
    dsimp [w]
    rw [add_sub_cancel]
  have hwnorm : w ⬝ᵥ w = 1 - c ^ 2 := by
    have hnorm : u ⬝ᵥ u = c ^ 2 + w ⬝ᵥ w := by
      rw [hdecomp]
      simp [dotProduct_add, dotProduct_smul, dotProduct_comm, hφn, hw_orth']
      dsimp [c]
      ring
    rw [hun] at hnorm
    linarith
  have hTu : u ⬝ᵥ (A *ᵥ u) = ε₀ * c ^ 2 + w ⬝ᵥ (A *ᵥ w) := by
    rw [hdecomp]
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      hφ, hcross1, hφn, hw_orth]
    dsimp [c]
    ring
  have hgap' : 0 < ε₁ - ε₀ := sub_pos.mpr hgap
  have hmain : (ε₁ - ε₀) * (1 - c ^ 2) ≤ u ⬝ᵥ (A *ᵥ u) - ε₀ := by
    have hw_bd : ε₁ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w) := hspec w hw_orth
    rw [hwnorm] at hw_bd
    rw [hTu]
    nlinarith
  have hle : 1 - c ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u) - ε₀) / (ε₁ - ε₀) := by
    rw [le_div_iff₀ hgap']
    simpa [mul_comm] using hmain
  simpa [c] using hle

/-- **Assemblage (Étape D) : la borne d'`e_2b` sur la matrice de Weil diagonale.**

`rayleigh_ritz_dotProduct` instancié sur `weilMatrix` (dont l'auto-adjonction est
`weilMatrix_dotProduct_selfAdjoint`) : le vrai `sin²∠ = 1 − (u ⬝ᵥ φ₀)²`, ⛔ le `1−1²` vacant. -/
theorem weilMatrix_rayleigh_ritz_dotProduct
    (lam ℓ : ℝ) (N : ℕ) (φ₀ u : Fin N → ℝ) (ε₀ ε₁ : ℝ)
    (hφ : weilMatrix lam ℓ N *ᵥ φ₀ = ε₀ • φ₀)
    (hφn : φ₀ ⬝ᵥ φ₀ = 1) (hun : u ⬝ᵥ u = 1)
    (hgap : ε₀ < ε₁)
    (hspec : ∀ v : Fin N → ℝ, v ⬝ᵥ φ₀ = 0 → ε₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (weilMatrix lam ℓ N *ᵥ v)) :
    1 - (u ⬝ᵥ φ₀) ^ 2 ≤ ((u ⬝ᵥ (weilMatrix lam ℓ N *ᵥ u)) - ε₀) / (ε₁ - ε₀) := by
  exact rayleigh_ritz_dotProduct N (weilMatrix lam ℓ N)
    (weilMatrix_dotProduct_selfAdjoint lam ℓ N) φ₀ u ε₀ ε₁ hφ hφn hun hgap hspec

/-- **Le gap consécutif du modèle fini est POSITIF** (Plan 1, certification structurelle).

Les entrées diagonales décroissent en `j` ⇒ l'écart `weilEntry_j − weilEntry_{j+1} > 0`.
C'est la borne inférieure structurelle du gap de la forme de Weil (la valeur numérique exacte
`7.838` à λ=50,ℓ=log 50 requiert une certification numérique externe, cf.
`connes/check_e2b_cgap_certifie.py` (VERDICT PASS) — ⛔ `norm_num` : `Real.log 50` est transcendant). -/
theorem weilGap_consecutive_pos (lam ℓ : ℝ) (hlam : 1 < lam) (hℓ : 0 < ℓ) (j : ℕ) :
    0 < weilEntry lam ℓ j - weilEntry lam ℓ (j + 1) :=
  sub_pos.mpr (weilEntry_antitone lam ℓ hlam hℓ j)

/-- **Valeurs propres du modèle fini (pont fini→continu, côté fini).**

Le vecteur de base `e_j = Pi.single j 1` est **vecteur propre** de la matrice de Weil diagonale,
de valeur propre `weilEntry lam ℓ j`. C'est le **Lemme A** rendu explicite : les valeurs propres
du modèle fini SONT les entrées diagonales, donc le gap fini est `weilEntry_j − weilEntry_{j+1}`
(positif par `weilGap_consecutive_pos`).

Le pont vers l'opérateur CONTINU `A_λ|H₊` est la convergence de Galerkin (résolvante compacte,
KLMN/Krein) : `spectralGap(λ) = lim_N (gap fini)` — cf. `DiagonaliteM` + le squelette
`E2bErrorControl` (où `spectralGap` reste `opaque`). -/
theorem weilMatrix_eigenvector (lam ℓ : ℝ) (N : ℕ) (j : Fin N) :
    weilMatrix lam ℓ N *ᵥ (Pi.single j (1 : ℝ)) = weilEntry lam ℓ j • (Pi.single j (1 : ℝ)) := by
  unfold weilMatrix
  rw [Matrix.diagonal_mulVec_single]
  ext i
  simp [Pi.single_apply]

/-- **Le gap est positif pour tout couple `j < k`** : les entrées diagonales décroissent
strictement en `j`, donc `weilEntry_j − weilEntry_k > 0`. (Généralise `weilGap_consecutive_pos`.) -/
theorem weilGap_pos (lam ℓ : ℝ) (hlam : 1 < lam) (hℓ : 0 < ℓ) (j k : ℕ) (hjk : j < k) :
    0 < weilEntry lam ℓ j - weilEntry lam ℓ k := by
  unfold weilEntry
  have hnum : 0 < (lam - 1) * (2 * ℓ ^ 2) := by
    have h1 : 0 < lam - 1 := sub_pos.mpr hlam
    have h2 : 0 < 2 * ℓ ^ 2 := by
      have : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
      positivity
    positivity
  have hsq : (j : ℝ) ^ 2 < (k : ℝ) ^ 2 := by
    have hlt : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact sq_lt_sq.mpr (by simpa [abs_of_nonneg hj, abs_of_nonneg hk] using hlt)
  have hden_mono : ℓ ^ 2 + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 < ℓ ^ 2 + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
    have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
    have hprod : 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 < 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
      exact mul_lt_mul_of_pos_left hsq hpi
    nlinarith
  have hden_pos_j : 0 < ℓ ^ 2 + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 := by
    have : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
    positivity
  have hden_pos_k : 0 < ℓ ^ 2 + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
    have : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
    positivity
  have hlt_div : (lam - 1) * (2 * ℓ ^ 2) / (ℓ ^ 2 + 4 * Real.pi ^ 2 * (k : ℝ) ^ 2) <
      (lam - 1) * (2 * ℓ ^ 2) / (ℓ ^ 2 + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ hden_pos_k hden_pos_j]
    exact mul_lt_mul_of_pos_left hden_mono hnum
  exact sub_pos.mpr hlt_div

/-- **Le gap fini `weilEntry₂ − weilEntry₃` est positif** — le cas exact cité par l'axiome du
pont fini→continu `E2bErrorControl.spectral_gap_uniform`. -/
theorem weilFiniteGap_pos (lam ℓ : ℝ) (hlam : 1 < lam) (hℓ : 0 < ℓ) :
    0 < weilEntry lam ℓ 2 - weilEntry lam ℓ 3 :=
  weilGap_pos lam ℓ hlam hℓ 2 3 (by norm_num)

/-- **Identification `⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp`** sur `EuclideanSpace ℝ (Fin N)`.

C'est le pont de notation entre la forme `⟪·,·⟫` (celle de `RayleighRitz.bound`) et la forme
`dotProduct` (celle de `weilMatrix_rayleigh_ritz_dotProduct`) : sur ℝ, `star = id`, donc le
produit scalaire de l'espace euclidien coïncide avec le produit scalaire usuel des fonctions. -/
lemma inner_eq_dotProduct_ofLp (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [star_trivial, dotProduct_comm]

/-- **Borne de Rayleigh–Ritz finie en forme `⟪·,·⟫`** (via l'identification
`inner_eq_dotProduct_ofLp`). C'est `weilMatrix_rayleigh_ritz_dotProduct` appliqué aux fonctions
sous-jacentes `φ₀.ofLp`, `u.ofLp` — donc la MÊME borne, exprimée dans le produit scalaire standard. -/
theorem weilMatrix_rayleigh_ritz (lam ℓ : ℝ) (N : ℕ)
    (φ₀ u : EuclideanSpace ℝ (Fin N)) (ε₀ ε₁ : ℝ)
    (hφ : weilMatrix lam ℓ N *ᵥ φ₀.ofLp = ε₀ • φ₀.ofLp)
    (hφn : φ₀.ofLp ⬝ᵥ φ₀.ofLp = 1) (hun : u.ofLp ⬝ᵥ u.ofLp = 1)
    (hgap : ε₀ < ε₁)
    (hspec : ∀ v : Fin N → ℝ, v ⬝ᵥ φ₀.ofLp = 0 →
      ε₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (weilMatrix lam ℓ N *ᵥ v)) :
    1 - (⟪u, φ₀⟫) ^ 2 ≤ (u.ofLp ⬝ᵥ (weilMatrix lam ℓ N *ᵥ u.ofLp) - ε₀) / (ε₁ - ε₀) := by
  rw [inner_eq_dotProduct_ofLp u φ₀]
  exact weilMatrix_rayleigh_ritz_dotProduct lam ℓ N φ₀.ofLp u.ofLp ε₀ ε₁ hφ hφn hun hgap hspec

/-- **Les entrées diagonales de la matrice de Weil sont strictement positives** (pour `1 < lam`
et `0 < ℓ`). C'est la positivité du symbole — la version FINIE de la positivité de Dirichlet–Lévy. -/
theorem weilEntry_pos (lam ℓ : ℝ) (hlam : 1 < lam) (hℓ : 0 < ℓ) (j : ℕ) :
    0 < weilEntry lam ℓ j := by
  unfold weilEntry
  have hnum : 0 < (lam - 1) * (2 * ℓ ^ 2) := by
    have h1 : 0 < lam - 1 := sub_pos.mpr hlam
    have h2 : 0 < 2 * ℓ ^ 2 := by
      have : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
      positivity
    positivity
  have hden : 0 < ℓ ^ 2 + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 := by
    have : 0 < ℓ ^ 2 := sq_pos_of_pos hℓ
    positivity
  exact div_pos hnum hden

/-- **Positivité (semidéfinie) du modèle FINI** : `0 ≤ x ⬝ᵥ (weilMatrix *ᵥ x)` pour tout vecteur `x`.
C'est la version finie de la bornitude inférieure (`lowerBounded`) de la forme de Weil — la
positivité de Dirichlet–Lévy sur la matrice diagonale (les valeurs propres `weilEntry lam ℓ j`
sont toutes `> 0`, et `x ⬝ᵥ (diagonal d *ᵥ x) = Σ_j d_j · x_j² ≥ 0`). -/
theorem weilMatrix_posSemidef (lam ℓ : ℝ) (hlam : 1 < lam) (hℓ : 0 < ℓ) (N : ℕ) :
    ∀ x : Fin N → ℝ, 0 ≤ x ⬝ᵥ (weilMatrix lam ℓ N *ᵥ x) := by
  intro x
  unfold weilMatrix dotProduct
  simp only [Matrix.mulVec_diagonal]
  apply Finset.sum_nonneg
  intro i _
  have hd : 0 < weilEntry lam ℓ i := weilEntry_pos lam ℓ hlam hℓ i
  have h' : x i * (weilEntry lam ℓ i * x i) = weilEntry lam ℓ i * (x i * x i) := by ring
  rw [h']
  exact mul_nonneg (le_of_lt hd) (mul_self_nonneg (x i))

/-- **Monotonie décroissante globale des entrées** : `j ≤ k ⟹ weilEntry k ≤ weilEntry j`
(les entrées décroissent en `j`, donc le minimum est atteint au plus grand indice). -/
theorem weilEntry_le_of_le (lam ℓ : ℝ) (hlam : 1 < lam) (hℓ : 0 < ℓ) {j k : ℕ} (hjk : j ≤ k) :
    weilEntry lam ℓ k ≤ weilEntry lam ℓ j := by
  by_cases h : j = k
  · subst k
    exact le_rfl
  · have hlt : j < k := lt_of_le_of_ne hjk h
    have hg := weilGap_pos lam ℓ hlam hℓ j k hlt
    linarith

/-- **Bornitude inférieure du modèle FINI (constante positive)** :
`weilEntry lam ℓ (N−1) · ‖x‖² ≤ x ⬝ᵥ (weilMatrix *ᵥ x)` — la version finie de
`HypothesisH1.lowerBounded` avec la constante explicite `C = weilEntry (N−1) > 0` (la plus petite
valeur propre, atteinte au plus grand indice par monotonie). -/
theorem weilMatrix_lowerBounded (lam ℓ : ℝ) (hlam : 1 < lam) (hℓ : 0 < ℓ) (N : ℕ) :
    ∀ x : Fin N → ℝ, weilEntry lam ℓ (N - 1) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (weilMatrix lam ℓ N *ᵥ x) := by
  intro x
  unfold weilMatrix dotProduct
  simp only [Matrix.mulVec_diagonal]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hle : weilEntry lam ℓ (N - 1) ≤ weilEntry lam ℓ i :=
    weilEntry_le_of_le lam ℓ hlam hℓ (by omega : (i : ℕ) ≤ N - 1)
  have hx : 0 ≤ x i * x i := mul_self_nonneg (x i)
  have h1 : weilEntry lam ℓ (N - 1) * (x i * x i) ≤ weilEntry lam ℓ i * (x i * x i) :=
    mul_le_mul_of_nonneg_right hle hx
  have h2 : x i * (weilEntry lam ℓ i * x i) = weilEntry lam ℓ i * (x i * x i) := by ring
  rw [h2]
  exact h1
