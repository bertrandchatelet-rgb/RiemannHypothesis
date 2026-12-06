/-
# AppendixE_Limit.lean — annexe E, §E.4 : le noyau du passage à la limite

Formalisation du **cœur spectral élémentaire** des étapes 3 et 4 de §E.4 de
`proof_en_article.md` (elles-mêmes la partie fine de [2, §6]) :

  A. Connes, W. van Suijlekom,
  *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*,
  Commun. Math. Phys. 406:312 (2025)

## Cadre

`E` est un espace préhilbertien réel quelconque (aucune hypothèse de dimension
finie), `T : E →ₗ[ℝ] E` est **symétrique** pour le produit scalaire (opérateur
associé à la forme quadratique `α ↦ ⟪Tα, α⟫`), `lam` est la valeur propre
minimale, `ξ` un vecteur propre **normalisé** (`‖ξ‖ = 1`, `Tξ = lam • ξ`) et
`δ > 0` l'**écart spectral** : la forme est `≥ lam + δ` sur l'orthogonal de `ξ`.

```
(E.8)   ⟪w, ξ⟫ = 0   ⟹   (lam + δ)‖w‖² ≤ ⟪Tw, w⟫.
```

## Ce qui est PROUVÉ ici (aucun axiome, aucun `sorry`)

| §E.4 | Contenu | Nom Lean |
|---|---|---|
| étape 3 | aucune valeur propre intermédiaire : `v ⊥ ξ`, `‖v‖ = 1` ⟹ `lam < ⟪Tv, v⟫` | `minimizer_unique` |
| étape 4 | **stabilité quantitative** `‖η − ⟨η,ξ⟩ξ‖ ≤ √(ε/δ)` si `⟪Tη, η⟫ ≤ lam + ε` | `minimizer_close` |
| étape 4 | forme séquentielle : `lam_N → lam` ⟹ `ξ_N → ξ` | `minimizers_tendsto` |

Ces trois énoncés sont la partie de §E.4 qui ne dépend **que** de l'algèbre
bilinéaire : ils remplacent les phrases « la projection spectrale de `η_ε` se
concentre sur `ξ` » et « `ξ_N` est, au signe près, la projection normalisée de
`η_ε` » de l'article.

## Ce qui n'est PAS dans ce fichier (et pourquoi)

1. **Étape 1** (existence, pour tout `ε > 0`, de `η_ε` pair avec `‖ξ − η_ε‖ < ε`
   et `⟪η_ε, η_ε⟫_Q < lam + ε`) : c'est l'énoncé « les polynômes trigonométriques
   forment un **cœur** de la forme ». Il demande la théorie des formes
   quadratiques fermables (Kato, *Perturbation Theory*, ch. VI), absente de
   Mathlib, et il est **faux** sans hypothèse de fermabilité : il reste donc une
   hypothèse explicite de §E.4, pas un théorème.
2. **Étape 2** (principe du min–max : `lam ≤ lam_N`, et `lam_N ≤ ⟪η_ε, η_ε⟫_Q`
   pour `N` assez grand) : Courant–Fischer n'est pas dans Mathlib ; l'énoncé est
   élémentaire mais demande de définir `lam_N` comme inf sur la sphère de `V_N`
   et de montrer que cet inf est atteint et vaut la plus petite valeur propre de
   la compression (`Matrix.IsHermitian.eigenvalues` + `eigenvectorBasis`).
3. **Étape 5** (pas fini) : `AppendixG_Finite.lean` (et `AppendixG_Det.lean` pour
   l'identité de déterminant E.3.4).
4. **Étape 6** (Hurwitz) : `Hurwitz.lean`
   (`Hurwitz.hurwitz_real_zeros_of_uniform`).
-/

import Mathlib

open Real

open scoped InnerProductSpace Topology

noncomputable section

namespace AppendixE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## 0. Deux développements bilinéaires explicites -/

/-- Développement de `⟪s • u + v, s • u + v⟫` (forme quadratique de l'identité). -/
lemma inner_expand (s : ℝ) (u v : E) :
    ⟪s • u + v, s • u + v⟫_ℝ
      = s ^ 2 * ⟪u, u⟫_ℝ + s * ⟪u, v⟫_ℝ + s * ⟪v, u⟫_ℝ + ⟪v, v⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Développement de `⟪T(s • u + v), s • u + v⟫` (polarisation de la forme). -/
lemma quad_expand (T : E →ₗ[ℝ] E) (s : ℝ) (u v : E) :
    ⟪T (s • u + v), s • u + v⟫_ℝ
      = s ^ 2 * ⟪T u, u⟫_ℝ + s * ⟪T u, v⟫_ℝ
        + s * ⟪T v, u⟫_ℝ + ⟪T v, v⟫_ℝ := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-! ## 1. Étape 3 : unicité du minimiseur (aucune valeur propre intermédiaire) -/

/-- **Étape 3 de §E.4 — simplicité par l'écart spectral.** Soit `ξ` le vecteur
propre minimal et supposons la forme `≥ lam + δ` sur `ξ^⊥` avec `δ > 0` (c'est
(E.8)). Alors **aucun** vecteur unitaire orthogonal à `ξ` n'a une énergie
`≤ lam` : le second niveau spectral est `≥ lam + δ`. Appliqué à la compression
`Q_N`, cela signifie que `lam_N` est **simple** (l'eigenspace des minimiseurs ne
peut pas être de dimension `≥ 2`, puisqu'il rencontrerait `ξ^⊥`). -/
theorem minimizer_unique (T : E →ₗ[ℝ] E) {lam δ : ℝ} (hδ : 0 < δ) {ξ v : E}
    (hgap : ∀ w : E, ⟪w, ξ⟫_ℝ = 0 → (lam + δ) * ‖w‖ ^ 2 ≤ ⟪T w, w⟫_ℝ)
    (hv : ‖v‖ = 1) (hvξ : ⟪v, ξ⟫_ℝ = 0) :
    lam < ⟪T v, v⟫_ℝ := by
  have h1 : (lam + δ) * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ := hgap v hvξ
  rw [hv] at h1
  norm_num at h1
  linarith

/-! ## 2. Étape 4 : stabilité quantitative du vecteur minimal -/

/-- **Étape 4 de §E.4 — stabilité du minimiseur ((E.10)).** Soit `T`
**symétrique**, `ξ` un vecteur propre normalisé (`‖ξ‖ = 1`, `Tξ = lam • ξ`) et
supposons la forme `≥ lam + δ` sur `ξ^⊥`, `δ > 0`. Alors tout vecteur unitaire
`η` dont l'énergie dépasse le minimum d'au plus `ε`,

```
⟪Tη, η⟫ ≤ lam + ε,
```

est à distance `≤ √(ε/δ)` de la **droite** `ℝξ` :

```
‖η − ⟨η,ξ⟩ξ‖ ≤ √(ε/δ).
```

C'est le contenu quantitatif de « la projection spectrale de `η_ε` sur `ℝξ`
absorbe toute la masse » : la composante de `η` dans `ξ^⊥` est contrôlée par
l'excès d'énergie divisé par l'écart spectral. Preuve : écrire `η = cξ + w`
avec `w ⊥ ξ`, développer `⟪Tη, η⟫ = lam·c² + ⟪Tw, w⟫` (les termes croisés
s'annulent par symétrie et orthogonalité), utiliser `c² + ‖w‖² = ‖η‖² = 1` et
(E.8). -/
theorem minimizer_close (T : E →ₗ[ℝ] E)
    (hT : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {lam δ ε : ℝ} (hδ : 0 < δ) {ξ : E} (hξ : ‖ξ‖ = 1) (hTξ : T ξ = lam • ξ)
    (hgap : ∀ w : E, ⟪w, ξ⟫_ℝ = 0 → (lam + δ) * ‖w‖ ^ 2 ≤ ⟪T w, w⟫_ℝ)
    {η : E} (hη : ‖η‖ = 1) (hΦη : ⟪T η, η⟫_ℝ ≤ lam + ε) :
    ‖η - ⟪η, ξ⟫_ℝ • ξ‖ ≤ Real.sqrt (ε / δ) := by
  set c : ℝ := ⟪η, ξ⟫_ℝ with hc
  set w : E := η - c • ξ with hw
  have hηeq : η = c • ξ + w := by rw [hw]; abel
  -- `w ⊥ ξ`
  have hwξ : ⟪w, ξ⟫_ℝ = 0 := by
    simp only [hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ, hc]
    ring
  -- annulation des termes croisés
  have hTξw : ⟪T ξ, w⟫_ℝ = 0 := by
    rw [hTξ, real_inner_smul_left, ← real_inner_comm ξ w, hwξ, mul_zero]
  have hTwξ : ⟪T w, ξ⟫_ℝ = 0 := by
    rw [hT w ξ, hTξ, real_inner_smul_right, hwξ, mul_zero]
  -- développement de l'énergie
  have hξξ : ⟪T ξ, ξ⟫_ℝ = lam := by
    rw [hTξ, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ]
    norm_num
  have hΦ : ⟪T η, η⟫_ℝ = lam * c ^ 2 + ⟪T w, w⟫_ℝ := by
    rw [hηeq, quad_expand, hξξ, hTξw, hTwξ]
    ring
  -- Pythagore : `c² + ‖w‖² = ‖η‖² = 1`
  have hcw : c ^ 2 + ‖w‖ ^ 2 = 1 := by
    have hξw : ⟪ξ, w⟫_ℝ = 0 := by rw [← real_inner_comm ξ w]; exact hwξ
    have hη2 : ⟪η, η⟫_ℝ = c ^ 2 + ‖w‖ ^ 2 := by
      rw [hηeq, inner_expand, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hξ,
        hξw, hwξ]
      ring
    rw [← hη2, real_inner_self_eq_norm_sq, hη]
    norm_num
  -- l'excès d'énergie borne la composante orthogonale
  have hkey : lam * c ^ 2 + (lam + δ) * ‖w‖ ^ 2 ≤ lam + ε := by
    calc lam * c ^ 2 + (lam + δ) * ‖w‖ ^ 2
        ≤ lam * c ^ 2 + ⟪T w, w⟫_ℝ := by linarith [hgap w hwξ]
      _ = ⟪T η, η⟫_ℝ := hΦ.symm
      _ ≤ lam + ε := hΦη
  have hsum : lam * c ^ 2 + lam * ‖w‖ ^ 2 = lam := by
    calc lam * c ^ 2 + lam * ‖w‖ ^ 2 = lam * (c ^ 2 + ‖w‖ ^ 2) := by ring
      _ = lam := by rw [hcw, mul_one]
  have hw2 : δ * ‖w‖ ^ 2 ≤ ε := by nlinarith [hkey, hsum]
  have hsq : ‖w‖ ^ 2 ≤ ε / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hsqrt : ‖w‖ ≤ Real.sqrt (ε / δ) := by
    rw [← Real.sqrt_sq (norm_nonneg w)]
    exact Real.sqrt_le_sqrt hsq
  simpa [hw] using hsqrt

/-- **Étape 4 de §E.4 — forme séquentielle.** Si `(η_n)` est une suite de
vecteurs unitaires dont l'énergie tend vers le minimum `lam`, alors les
minimiseurs se rapprochent de la droite `ℝξ` :

```
⟪Tη_n, η_n⟫ → lam   ⟹   ‖η_n − ⟨η_n,ξ⟩ξ‖ → 0.
```

C'est `ξ_N → ξ` de (E.10) sous sa forme utilisable : on n'a pas besoin de la
vitesse, seulement de la convergence. -/
theorem minimizers_tendsto (T : E →ₗ[ℝ] E)
    (hT : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {lam δ : ℝ} (hδ : 0 < δ) {ξ : E} (hξ : ‖ξ‖ = 1) (hTξ : T ξ = lam • ξ)
    (hgap : ∀ w : E, ⟪w, ξ⟫_ℝ = 0 → (lam + δ) * ‖w‖ ^ 2 ≤ ⟪T w, w⟫_ℝ)
    (η : ℕ → E) (hη : ∀ n, ‖η n‖ = 1)
    (hconv : Filter.Tendsto (fun n => ⟪T (η n), η n⟫_ℝ) Filter.atTop (𝓝 lam)) :
    Filter.Tendsto (fun n => ‖η n - ⟪η n, ξ⟫_ℝ • ξ‖) Filter.atTop (𝓝 0) := by
  have hbound : ∀ n, ‖η n - ⟪η n, ξ⟫_ℝ • ξ‖
      ≤ Real.sqrt ((⟪T (η n), η n⟫_ℝ - lam) / δ) := by
    intro n
    exact minimizer_close (T := T) (hT := hT) (hδ := hδ) (hξ := hξ) (hTξ := hTξ)
      (hgap := hgap) (hη := hη n) (ε := ⟪T (η n), η n⟫_ℝ - lam) (by linarith)
  refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
  have h1 : Filter.Tendsto (fun n => (⟪T (η n), η n⟫_ℝ - lam) / δ) Filter.atTop (𝓝 0) := by
    simpa using (hconv.sub_const lam).div_const δ
  have h2 : Filter.Tendsto (fun n => Real.sqrt ((⟪T (η n), η n⟫_ℝ - lam) / δ))
      Filter.atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.tendsto 0 |>.comp h1
  simpa using h2

/-- **Galerkin min–max, monotonicity half (Courant–Fischer, elementary part).**
Restricting the Rayleigh-quotient minimization of `T` to a subspace `V` can only **raise**
the infimum:

```
inf_{x ∈ V, ‖x‖ = 1} ⟪T x, x⟫  ≥  inf_{x, ‖x‖ = 1} ⟪T x, x⟫ .
```

This is the direction `lam ≤ lam_N` of the Galerkin bridge: the continuous minimum lies
below every finite (Galerkin) minimum. It is the elementary half of the `galerkin_gap_bridge`
input — the other half (`lam_N` is attained and equals the smallest eigenvalue of the
compression) needs `Matrix.IsHermitian.eigenvalues`, still absent from this file. -/
theorem galerkin_rayleigh_mono (T : E →ₗ[ℝ] E) (V : Subspace ℝ E)
    (hbdd : BddBelow {r : ℝ | ∃ x : {x : E // ‖x‖ = 1}, r = ⟪T x.1, x.1⟫_ℝ})
    (hnonempty : ∃ y : E, y ∈ V ∧ ‖y‖ = 1) :
    sInf {r : ℝ | ∃ y : {y : E // y ∈ V ∧ ‖y‖ = 1}, r = ⟪T y.1, y.1⟫_ℝ} ≥
      sInf {r : ℝ | ∃ x : {x : E // ‖x‖ = 1}, r = ⟪T x.1, x.1⟫_ℝ} := by
  rw [ge_iff_le]
  refine csInf_le_csInf hbdd ?_ ?_
  · rcases hnonempty with ⟨y, hyV, hy1⟩
    exact ⟨⟪T y, y⟫_ℝ, ⟨⟨y, ⟨hyV, hy1⟩⟩, rfl⟩⟩
  · rintro r ⟨y, rfl⟩
    exact ⟨⟨y.1, y.2.2⟩, rfl⟩

end AppendixE
