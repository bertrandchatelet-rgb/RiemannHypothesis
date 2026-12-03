/-
# AppendixG_Finite.lean — annexe G : le pas fini (CVS 2025, §5)

Formalisation du **cœur d'algèbre linéaire réelle** du théorème 5.6 de

  A. Connes, W. van Suijlekom,
  *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*,
  Commun. Math. Phys. 406:312 (2025)

c'est-à-dire du « pas fini » sur lequel repose la Step 2 de §4.2 de l'article
(voir `plan_annexe_G.md`, sections G.5.1 – G.5.4).

## Ce qui est PROUVÉ ici (aucun axiome, aucun `sorry`)

| Annexe G | Contenu | Nom Lean |
|---|---|---|
| G.5.1 (i)  | `q` symétrique ; `q_{σi,σj} = q_{i,j}` (γ-invariance) | `qM_isSymm`, `qM_comp_reflection` |
| G.5.1 (ii) | **relation de commutation** `Dq − qD = |β⟩⟨η| − |η⟩⟨β|` (éq. (16)) | `L51_comm` |
| G.5.2 (i)  | `q ξ = 0`, `⟨β,ξ⟩ = 0` ⟹ `q(Dξ) = −⟨η,ξ⟩ β` | `L52_i` |
| G.5.2 (ii) | **auto-adjointicé** de `D′ = D − |Dξ⟩⟨η|` pour `⟨·|·⟩_Q` | `L52_ii_isSymm`, `L52_ii_bilinear` |
| —          | `D′ξ = 0` (descente au quotient `E = ℝⁿ/ℝξ`) | `Dp_mulVec_xi` |
| G.5.4 ét. 4 | théorème spectral : spectre réel ⟹ racines réelles | `charpoly_root_im_eq_zero` |
| R6         | `ξ` paire ⟹ `⟨β,ξ⟩ = 0` (β impaire) | `beta_dotProduct_xi_eq_zero` |

## Ce qui n'est PAS dans ce fichier (et où c'est traité)

1. **Lemme 5.3** (`Det(D′ − s) = −s ∏_i (i − s) · Σ_j ξ_j/(j − s)`), c'est-à-dire
   le déterminant d'une perturbation de rang un sur le quotient `E` : c'est
   l'énoncé G.5.3 ; il demande l'algèbre `(D − s)⁻¹` sur `E` (qui exige
   `s ∉ {x_i}`) et la formule `det(1 + A) = 1 + tr A` pour `A` de rang un.
   Aucune difficulté conceptuelle, mais un calcul séparé (fichier à venir :
   `AppendixG_Det.lean`).
2. **L'interlacement** de Shannon (Prop. 5.5 + Thm. 5.6 (ii)) : les zéros de
   `ξ̂(z) = 2 e^{−iz/2} sin(z/2) Σ_j ξ_j/(z − 2πj)` — c'est G.5.5.
3. **Le passage à la limite** (Hurwitz, §6 de [CVS]) : déjà formalisé dans
   `Hurwitz.lean` (`hurwitz_real_zeros_of_uniform`) ; l'assemblage est l'objet
   de la section G.6 et du fichier à venir `AppendixG_Limit.lean`.

## Convention d'indexation

Plutôt que d'indexer par `Fin (2N+1)` avec les identifications `i ↦ i − N`, on
indexe par `Fin n` muni de **paramètres réels arbitraires** `x : Fin n → ℝ`
(dans l'application : `x i = i − N`). La seule hypothèse de non-dégénérescence
utilisée est `Function.Injective x` (pour la symétrie de `q`).
-/

import Mathlib

open Matrix

noncomputable section

namespace AppendixG

variable {n : ℕ}

/-! ## 1. Cadre : la matrice de forme (11) -/

/-- `D = diag(x)`, la matrice diagonale des paramètres spectraux (`D e_j = x_j e_j`). -/
def Dm (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then x i else 0

/-- Le vecteur `η = Σ_j e_j` est la fonction constante `1 : Fin n → ℝ`.
C'est aussi le vecteur `β = Σ_j b(x_j) e_j` ci-dessous. -/
def beta (b : ℝ → ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun j => b (x j)

/-- La matrice de la forme (11) de [CVS §4] :
`q_{ij} = a(x_i)` si `i = j`, et `q_{ij} = (b(x_i) − b(x_j))/(x_i − x_j)` sinon.
C'est une **différence divisée** ; c'est là que se concentre tout le contenu. -/
def qM (x : Fin n → ℝ) (a b : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then a (x i) else (b (x i) - b (x j)) / (x i - x j)

/-- `D′ = D − |Dξ⟩⟨η|` : la perturbation de rang un du lemme 5.2 de [CVS]. -/
def Dp (x : Fin n → ℝ) (ξ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Dm x - vecMulVec (Dm x *ᵥ ξ) (1 : Fin n → ℝ)

/-! ## 2. Lemmes élémentaires sur `D`, `η`, `β` -/

/-- `D` est symétrique. -/
lemma Dm_transpose (x : Fin n → ℝ) : (Dm x)ᵀ = Dm x := by
  ext i j
  simp only [Matrix.transpose_apply, Dm]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun hh => h hh.symm
    simp [h, h']

/-- Action de `D` sur un vecteur : `(D ξ)_i = x_i ξ_i`. -/
lemma Dm_mulVec_apply (x ξ : Fin n → ℝ) (i : Fin n) : (Dm x *ᵥ ξ) i = x i * ξ i := by
  simp only [Dm, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Entrée `(i,j)` du produit `D * M`. -/
lemma diag_mul_apply (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Dm x * M) i j = x i * M i j := by
  simp only [Dm, Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Entrée `(i,j)` du produit `M * D`. -/
lemma mul_diag_apply (x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (M * Dm x) i j = M i j * x j := by
  simp only [Dm, Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Version « réelle » de `Matrix.vecMulVec_mulVec` : pour `α = ℝ`,
`|u⟩⟨v| w = (v · w) u`. (La version Mathlib fait apparaître `MulOpposite`,
inutile ici.) -/
lemma vecMulVec_mulVec_real (u v w : Fin n → ℝ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  ext i
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `M v = v · Mᵀ` : la transposée, écrite avec `vecMul`. -/
lemma mulVec_eq_vecMul_transpose (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    M *ᵥ x = x ᵥ* Mᵀ := by
  rw [← Matrix.mulVec_transpose (A := Mᵀ), Matrix.transpose_transpose]

/-! ## 3. Lemme 5.1 de [CVS] -/

/-- **Lemme 5.1 (i).** La matrice (11) est **symétrique** (sans hypothèse sur `x`). -/
theorem qM_isSymm (x : Fin n → ℝ) (a b : ℝ → ℝ) :
    (qM x a b)ᵀ = qM x a b := by
  ext i j
  simp only [Matrix.transpose_apply, qM]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun hh => hij hh.symm
    simp only [hij, hji, if_false]
    have hb₁ : b (x j) - b (x i) = -(b (x i) - b (x j)) := by ring
    have hb₂ : x j - x i = -(x i - x j) := by ring
    rw [hb₁, hb₂, neg_div_neg_eq]

/-- **Lemme 5.1 (i′) — γ-invariance.** Si `σ` réalise `x ↦ −x` (`x (σ i) = −x i`),
si `a` est paire et `b` impaire, alors `q_{σ i, σ j} = q_{i,j}` : autrement dit
`γ q γ = q` pour la réflexion `γ e_i = e_{σ i}`. -/
theorem qM_comp_reflection (x : Fin n → ℝ) (a b : ℝ → ℝ) (σ : Fin n ≃ Fin n)
    (hx : ∀ i, x (σ i) = -x i) (ha : ∀ y, a (-y) = a y) (hb : ∀ y, b (-y) = -b y)
    (i j : Fin n) : qM x a b (σ i) (σ j) = qM x a b i j := by
  by_cases hij : i = j
  · subst hij
    simp only [qM, if_true]
    rw [hx, ha]
  · have hσij : σ i ≠ σ j := fun h => hij (σ.injective h)
    have hji : j ≠ i := fun h => hij h.symm
    simp only [qM, hσij, hij, if_false]
    rw [hx, hx, hb, hb]
    have e1 : -b (x i) - -b (x j) = -(b (x i) - b (x j)) := by ring
    have e2 : -x i - -x j = -(x i - x j) := by ring
    rw [e1, e2, neg_div_neg_eq]

/-- **Lemme 5.1 (ii) — la relation de commutation `(16)`.**
`D q − q D = |β⟩⟨η| − |η⟩⟨β|`.

C'est l'identité centrale : elle exprime exactement que les entrées hors diagonale
de `q` sont les différences divisées de `b`, puisque
`(Dq − qD)_{ij} = (x_i − x_j) q_{ij} = b(x_i) − b(x_j)`. -/
theorem L51_comm (x : Fin n → ℝ) (a b : ℝ → ℝ) :
    Dm x * qM x a b - qM x a b * Dm x
      = vecMulVec (beta b x) (1 : Fin n → ℝ) - vecMulVec (1 : Fin n → ℝ) (beta b x) := by
  ext i j
  have h1 : (Dm x * qM x a b - qM x a b * Dm x) i j
      = x i * qM x a b i j - qM x a b i j * x j := by
    rw [Matrix.sub_apply, diag_mul_apply, mul_diag_apply]
  have h2 : (vecMulVec (beta b x) (1 : Fin n → ℝ)
      - vecMulVec (1 : Fin n → ℝ) (beta b x)) i j = b (x i) - b (x j) := by
    rw [Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply]
    simp [beta]
  rw [h1, h2]
  by_cases hij : i = j
  · subst hij
    simp [qM]
    ring
  · by_cases hxij : x i = x j
    · simp [qM, hij, hxij]
    · have hc : x i - x j ≠ 0 := sub_ne_zero.mpr hxij
      simp only [qM, hij, ite_false]
      calc x i * ((b (x i) - b (x j)) / (x i - x j))
            - ((b (x i) - b (x j)) / (x i - x j)) * x j
          = (x i - x j) * ((b (x i) - b (x j)) / (x i - x j)) := by ring
        _ = b (x i) - b (x j) := mul_div_cancel₀ _ hc

/-! ## 4. Lemme 5.2 de [CVS] -/

/-- **Lemme 5.2 (i).** Si `q ξ = 0` et `⟨β,ξ⟩ = 0` (par exemple parce que β est
impaire et ξ paire, cf. `beta_dotProduct_xi_eq_zero`), alors
`q (D ξ) = −⟨η,ξ⟩ β`.

Preuve : appliquer `(16)` à `ξ`, en utilisant `q ξ = 0` et `⟨β,ξ⟩ = 0`. -/
theorem L52_i (x : Fin n → ℝ) (a b : ℝ → ℝ) (ξ : Fin n → ℝ)
    (hqξ : qM x a b *ᵥ ξ = 0) (hβξ : (beta b x) ⬝ᵥ ξ = 0) :
    qM x a b *ᵥ (Dm x *ᵥ ξ) = -(((1 : Fin n → ℝ) ⬝ᵥ ξ) • beta b x) := by
  have key : (Dm x * qM x a b - qM x a b * Dm x) *ᵥ ξ
      = (vecMulVec (beta b x) (1 : Fin n → ℝ)
          - vecMulVec (1 : Fin n → ℝ) (beta b x)) *ᵥ ξ := by
    rw [L51_comm x a b]
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hqξ,
      Matrix.mulVec_zero, Matrix.sub_mulVec, vecMulVec_mulVec_real,
      vecMulVec_mulVec_real, hβξ, zero_smul, sub_zero] at key
  simp only [zero_sub] at key
  exact neg_eq_iff_eq_neg.mp key

/-- **Lemme 5.2 (ii) — auto-adjointicé de `D′` pour `⟨f,g⟩_Q = ⟪f, q g⟫`.**
Sous les hypothèses `q` symétrique, `q(Dξ) = −⟨η,ξ⟩ β` (lemme 5.2 (i)) et
`⟨η,ξ⟩ = 1`, la matrice `q D′` est **symétrique** — ce qui est exactement dire que
`D′` est auto-adjoint pour la forme `⟨·,·⟩_Q`.

C'est le point délicat R4 de l'annexe : la forme `⟨·,·⟩_Q` n'est que
semi-définie positive ; l'énoncé ci-dessus est l'identité matricielle qui reste
vraie sans quotient, et l'auto-adjointicé **sur le quotient** `E = ℝⁿ/ℝξ` s'en
déduit (avec `Dp_mulVec_xi`). -/
theorem L52_ii_isSymm (x : Fin n → ℝ) (a b : ℝ → ℝ) (ξ : Fin n → ℝ)
    (hq : (qM x a b)ᵀ = qM x a b)
    (hqDξ : qM x a b *ᵥ (Dm x *ᵥ ξ) = -(((1 : Fin n → ℝ) ⬝ᵥ ξ) • beta b x))
    (hηξ : (1 : Fin n → ℝ) ⬝ᵥ ξ = 1) :
    (qM x a b * Dp x ξ)ᵀ = qM x a b * Dp x ξ := by
  have hDq : Dm x * qM x a b = qM x a b * Dm x
      + (vecMulVec (beta b x) (1 : Fin n → ℝ)
          - vecMulVec (1 : Fin n → ℝ) (beta b x)) := by
    rw [← L51_comm x a b]; abel
  have hL : qM x a b * Dp x ξ
      = qM x a b * Dm x + vecMulVec (beta b x) (1 : Fin n → ℝ) := by
    rw [Dp, Matrix.mul_sub, Matrix.mul_vecMulVec, hqDξ, hηξ, one_smul,
      Matrix.neg_vecMulVec, sub_neg_eq_add]
  calc (qM x a b * Dp x ξ)ᵀ
      = (qM x a b * Dm x + vecMulVec (beta b x) (1 : Fin n → ℝ))ᵀ := by rw [hL]
    _ = (qM x a b * Dm x)ᵀ + (vecMulVec (beta b x) (1 : Fin n → ℝ))ᵀ := by
          rw [Matrix.transpose_add]
    _ = (Dm x)ᵀ * (qM x a b)ᵀ + vecMulVec (1 : Fin n → ℝ) (beta b x) := by
          rw [Matrix.transpose_mul, Matrix.transpose_vecMulVec]
    _ = Dm x * qM x a b + vecMulVec (1 : Fin n → ℝ) (beta b x) := by
          rw [Dm_transpose, hq]
    _ = qM x a b * Dm x + vecMulVec (beta b x) (1 : Fin n → ℝ)
          - vecMulVec (1 : Fin n → ℝ) (beta b x) + vecMulVec (1 : Fin n → ℝ) (beta b x) := by
          rw [hDq]; abel
    _ = qM x a b * Dm x + vecMulVec (beta b x) (1 : Fin n → ℝ) := by abel
    _ = qM x a b * Dp x ξ := by rw [hL]

/-- **Corollaire : l'identité d'auto-adjointicé**, sous forme bilinéaire :
`⟨D′f, g⟩_Q = ⟨f, D′g⟩_Q` pour tous `f, g`, où `⟨f,g⟩_Q = ⟪f, q g⟫`. -/
theorem L52_ii_bilinear (x : Fin n → ℝ) (a b : ℝ → ℝ) (ξ : Fin n → ℝ)
    (hq : (qM x a b)ᵀ = qM x a b)
    (hSymm : (qM x a b * Dp x ξ)ᵀ = qM x a b * Dp x ξ) :
    ∀ f g : Fin n → ℝ,
      (Dp x ξ *ᵥ f) ⬝ᵥ (qM x a b *ᵥ g)
        = f ⬝ᵥ (qM x a b *ᵥ (Dp x ξ *ᵥ g)) := by
  intro f g
  calc (Dp x ξ *ᵥ f) ⬝ᵥ (qM x a b *ᵥ g)
      = ((Dp x ξ *ᵥ f) ᵥ* qM x a b) ⬝ᵥ g := Matrix.dotProduct_mulVec _ _ _
    _ = (qM x a b *ᵥ (Dp x ξ *ᵥ f)) ⬝ᵥ g := by
          rw [← Matrix.mulVec_transpose, hq]
    _ = ((qM x a b * Dp x ξ) *ᵥ f) ⬝ᵥ g := by rw [← Matrix.mulVec_mulVec]
    _ = (f ᵥ* (qM x a b * Dp x ξ)ᵀ) ⬝ᵥ g := by
          rw [mulVec_eq_vecMul_transpose]
    _ = (f ᵥ* (qM x a b * Dp x ξ)) ⬝ᵥ g := by rw [hSymm]
    _ = f ⬝ᵥ ((qM x a b * Dp x ξ) *ᵥ g) := by rw [← Matrix.dotProduct_mulVec]
    _ = f ⬝ᵥ (qM x a b *ᵥ (Dp x ξ *ᵥ g)) := by rw [Matrix.mulVec_mulVec]

/-- **`D′ ξ = 0`.** La raison pour laquelle `D′` descend au quotient `E = ℝⁿ/ℝξ` :
elle ne dépend que de `⟨η,ξ⟩ = 1`. -/
theorem Dp_mulVec_xi (x : Fin n → ℝ) (ξ : Fin n → ℝ)
    (hηξ : (1 : Fin n → ℝ) ⬝ᵥ ξ = 1) : Dp x ξ *ᵥ ξ = 0 := by
  rw [Dp, Matrix.sub_mulVec, vecMulVec_mulVec_real, hηξ, one_smul, sub_self]

/-! ## 5. L'étape spectrale : spectre réel ⟹ racines réelles (G.5.4, étape 4) -/

/-- **Théorème spectral, forme utilisée en G.5.4.** Le polynôme caractéristique
d'une matrice hermitienne est un produit de facteurs linéaires à racines
**réelles** ; en particulier toute racine de `charpoly` est réelle.

C'est ce qui remplace, dans la preuve de [CVS], l'affirmation
« le spectre de `D″` est réel, donc `Det(D′ − s) = −s ∏_j (λ_j − s)` a ses
racines `λ_j` réelles ». -/
theorem charpoly_root_im_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.IsHermitian) {z : ℂ} (hz : A.charpoly.IsRoot z) : z.im = 0 := by
  have hmem : z ∈ A.charpoly.roots :=
    (Polynomial.mem_roots (A.charpoly_monic.ne_zero)).mpr hz
  rw [hA.roots_charpoly_eq_eigenvalues] at hmem
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hz' : z = ((hA.eigenvalues i : ℝ) : ℂ) := hi.symm
  simp [hz']

/-! ## 6. Parité : `⟨β,ξ⟩ = 0` (point R6 de l'annexe) -/

/-- **Parité ⟹ orthogonalité.** Si `σ` réalise `x ↦ −x`, si `b` est **impaire** et
`ξ` **paire** (`ξ (σ i) = ξ i`), alors `⟨β,ξ⟩ = Σ_i b(x_i) ξ_i = 0`.

C'est l'hypothèse de parité du théorème 5.6 de [CVS] sous sa forme utilisable :
elle **n'est pas** une conséquence de `dim ker q = 1` (cf. le contre-exemple
numérique du §0.4 de `plan_annexe_G.md`), c'est une hypothèse à énoncer. -/
theorem beta_dotProduct_xi_eq_zero (x : Fin n → ℝ) (b : ℝ → ℝ) (ξ : Fin n → ℝ)
    (σ : Fin n ≃ Fin n) (hx : ∀ i, x (σ i) = -x i) (hb : ∀ y, b (-y) = -b y)
    (hξ : ∀ i, ξ (σ i) = ξ i) :
    (beta b x) ⬝ᵥ ξ = 0 := by
  have h1 : ∑ i, beta b x i * ξ i = ∑ i, beta b x (σ i) * ξ (σ i) :=
    (Equiv.sum_comp σ (fun j => beta b x j * ξ j)).symm
  have h2 : ∑ i, beta b x (σ i) * ξ (σ i) = -∑ i, beta b x i * ξ i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [beta, beta, hx, hb, hξ]
    ring
  have hS : ∑ i, beta b x i * ξ i = 0 := by
    have h := h1.trans h2
    linarith
  simpa [dotProduct] using hS

end AppendixG
