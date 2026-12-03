/-
# RayleighRitz.lean — borne de Rayleigh–Ritz (facteur 1)

Cœur d'`e_2b` : `1 − ⟪u, φ₀⟫ ^ 2 ≤ (⟪u, T u⟫ − ε₀) / (ε₁ − ε₀)`.
Prouvée SANS axiome (0 `sorry`, 0 `axiom`) : décomposition orthogonale + min-max du 2ᵉ niveau.
Pendant numérique : `connes/check_e2b_rayleigh_ritz_facteur1.py`.
-/

import Mathlib

open scoped RealInnerProductSpace

namespace RayleighRitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Décomposition orthogonale : si `⟪w, φ⟫ = 0` et `‖φ‖ = 1`,
alors `‖c • φ + w‖² = c² + ‖w‖²`. -/
lemma norm_sq_decomp (φ w : H) (c : ℝ) (hφn : ‖φ‖ = 1) (hw : ⟪w, φ⟫ = 0) :
    ‖c • φ + w‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (c • φ + w), ← real_inner_self_eq_norm_sq w]
  have hw' : ⟪φ, w⟫ = 0 := by
    rw [real_inner_comm w φ]
    exact hw
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [real_inner_self_eq_norm_sq φ, hφn, hw, hw']
  simp
  ring

/-- **Borne de Rayleigh–Ritz (facteur 1).** -/
theorem bound
    (T : H →ₗ[ℝ] H)
    (hself : ∀ x y : H, ⟪T x, y⟫ = ⟪x, T y⟫)
    (φ₀ u : H) (ε₀ ε₁ : ℝ)
    (hφ : T φ₀ = ε₀ • φ₀)
    (hφn : ‖φ₀‖ = 1) (hun : ‖u‖ = 1)
    (hgap : ε₀ < ε₁)
    (hspec : ∀ v : H, ⟪v, φ₀⟫ = 0 → ε₁ * ‖v‖ ^ 2 ≤ ⟪v, T v⟫) :
    1 - (⟪u, φ₀⟫) ^ 2 ≤ (⟪u, T u⟫ - ε₀) / (ε₁ - ε₀) := by
  let c : ℝ := ⟪u, φ₀⟫
  let w : H := u - c • φ₀
  have hw_orth : ⟪w, φ₀⟫ = 0 := by
    dsimp [w, c]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hφn]
    simp
  have hcross1 : ⟪φ₀, T w⟫ = 0 := by
    rw [← hself φ₀ w]
    rw [hφ]
    rw [inner_smul_left]
    rw [real_inner_comm w φ₀]
    rw [hw_orth]
    simp
  have hcross2 : ⟪w, T φ₀⟫ = 0 := by
    rw [hφ]
    rw [inner_smul_right]
    rw [hw_orth]
    simp
  have hdecomp : u = c • φ₀ + w := by
    dsimp [w]
    rw [add_sub_cancel]
  have hwnorm : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    have hnorm : ‖u‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 := by
      rw [hdecomp]
      exact norm_sq_decomp φ₀ w c hφn hw_orth
    rw [hun] at hnorm
    linarith
  have hTu : ⟪u, T u⟫ = ε₀ * c ^ 2 + ⟪w, T w⟫ := by
    rw [hdecomp]
    rw [map_add, map_smul]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    rw [hcross1, hcross2]
    rw [hφ]
    simp only [inner_smul_right]
    rw [real_inner_self_eq_norm_sq φ₀, hφn]
    simp
    dsimp [c]
    ring
  have hgap' : 0 < ε₁ - ε₀ := sub_pos.mpr hgap
  have hmain : (ε₁ - ε₀) * (1 - c ^ 2) ≤ ⟪u, T u⟫ - ε₀ := by
    have hw_bd : ε₁ * ‖w‖ ^ 2 ≤ ⟪w, T w⟫ := hspec w hw_orth
    rw [hwnorm] at hw_bd
    rw [hTu]
    nlinarith
  have hle : 1 - c ^ 2 ≤ (⟪u, T u⟫ - ε₀) / (ε₁ - ε₀) := by
    rw [le_div_iff₀ hgap']
    simpa [mul_comm] using hmain
  simpa [c] using hle

/-! ### Décomposition spectrale (fondation du min-max / Courant–Fischer) -/

/-- **Décomposition spectrale du quotient de Rayleigh** : pour un opérateur symétrique `T` en
dimension finie, de base propre orthonormée `e_i` (`eigenvectorBasis`) et valeurs propres `λ_i`
(`eigenvalues`, ordre décroissant), on a `⟪T x, x⟫ = ∑ λ_i · |⟪x, e_i⟫|²`. C'est la fondation du
min-max (Courant–Fischer) et des bornes de Rayleigh–Ritz, qui bornent les valeurs propres par des
fonctions-test. -/
theorem inner_apply_inner_self_eq_sum_eigenvalues
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) (x : E) :
    ⟪T x, x⟫ = ∑ i : Fin n, hT.eigenvalues hn i * (⟪x, hT.eigenvectorBasis hn i⟫ : ℝ) ^ 2 := by
  let b : OrthonormalBasis (Fin n) ℝ E := hT.eigenvectorBasis hn
  have hparse := b.sum_inner_mul_inner (T x) x
  rw [← hparse]
  apply Finset.sum_congr rfl
  intro i _
  have hev : T (b i) = hT.eigenvalues hn i • b i :=
    Module.End.HasUnifEigenvector.apply_eq_smul (hT.hasEigenvector_eigenvectorBasis hn i)
  calc
    ⟪T x, b i⟫ * ⟪b i, x⟫ = ⟪x, T (b i)⟫ * ⟪b i, x⟫ := by rw [hT x (b i)]
    _ = ⟪x, hT.eigenvalues hn i • b i⟫ * ⟪b i, x⟫ := by rw [hev]
    _ = (hT.eigenvalues hn i * ⟪x, b i⟫) * ⟪b i, x⟫ := by rw [inner_smul_right]
    _ = hT.eigenvalues hn i * ((⟪x, b i⟫ : ℝ) ^ 2) := by
      rw [real_inner_comm x (b i)]
      ring

/-- **Borne de Rayleigh–Ritz (queue)** : si `x` est orthogonal aux `k` premiers vecteurs propres
`e_0, …, e_{k−1}`, alors `⟪T x, x⟫ ≤ λ_k · ‖x‖²` (seules les valeurs propres `≤ λ_k` contribuent).
C'est la direction « supérieure » du min-max (Courant–Fischer). -/
theorem inner_apply_inner_self_le_eigenvalue_of_orthogonal_head
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n)
    {k : ℕ} (hk : k < n) (x : E)
    (hx : ∀ i : Fin n, (i : ℕ) < k → ⟪x, hT.eigenvectorBasis hn i⟫ = 0) :
    ⟪T x, x⟫ ≤ hT.eigenvalues hn ⟨k, hk⟩ * ‖x‖ ^ 2 := by
  rw [inner_apply_inner_self_eq_sum_eigenvalues T hT hn x]
  have hparse : ∑ i : Fin n, (⟪x, hT.eigenvectorBasis hn i⟫ : ℝ) ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner x x]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm x (hT.eigenvectorBasis hn i)]
    ring
  rw [← hparse]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hik : (i : ℕ) < k
  · have hz : ⟪x, hT.eigenvectorBasis hn i⟫ = 0 := hx i hik
    rw [hz]
    simp
  · have hle : hT.eigenvalues hn i ≤ hT.eigenvalues hn ⟨k, hk⟩ := by
      exact (hT.eigenvalues_antitone hn) (le_of_not_gt hik)
    have hnonneg : 0 ≤ (⟪x, hT.eigenvectorBasis hn i⟫ : ℝ) ^ 2 := sq_nonneg _
    exact mul_le_mul_of_nonneg_right hle hnonneg

/-- **Borne de Rayleigh–Ritz (tête)** : si `x` est orthogonal aux vecteurs propres au-delà de `k`
(`e_{k+1}, …, e_{n−1}`), alors `λ_k · ‖x‖² ≤ ⟪T x, x⟫` (seules les valeurs propres `≥ λ_k`
contribuent). C'est la direction « inférieure » du min-max (Courant–Fischer). -/
theorem eigenvalue_mul_norm_sq_le_inner_apply_inner_self_of_orthogonal_tail
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n)
    {k : ℕ} (hk : k < n) (x : E)
    (hx : ∀ i : Fin n, k < (i : ℕ) → ⟪x, hT.eigenvectorBasis hn i⟫ = 0) :
    hT.eigenvalues hn ⟨k, hk⟩ * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  rw [inner_apply_inner_self_eq_sum_eigenvalues T hT hn x]
  have hparse : ∑ i : Fin n, (⟪x, hT.eigenvectorBasis hn i⟫ : ℝ) ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner x x]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm x (hT.eigenvectorBasis hn i)]
    ring
  rw [← hparse]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hik : k < (i : ℕ)
  · have hz : ⟪x, hT.eigenvectorBasis hn i⟫ = 0 := hx i hik
    rw [hz]
    simp
  · have hle : hT.eigenvalues hn ⟨k, hk⟩ ≤ hT.eigenvalues hn i := by
      exact (hT.eigenvalues_antitone hn) (le_of_not_gt hik)
    have hnonneg : 0 ≤ (⟪x, hT.eigenvectorBasis hn i⟫ : ℝ) ^ 2 := sq_nonneg _
    exact mul_le_mul_of_nonneg_right hle hnonneg

/-- **Atteinte du min-max** : le quotient de Rayleigh vaut exactement `λ_k` au vecteur propre
`e_k`. (C'est la borne de Rayleigh–Ritz rendue **stricte** : le supremum sur la sphère de
l'orthogonal des `k` premiers vecteurs propres est atteint en `e_k`.) -/
theorem eigenvalue_eq_inner_apply_inner_self
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) (k : Fin n) :
    hT.eigenvalues hn k = ⟪T (hT.eigenvectorBasis hn k), hT.eigenvectorBasis hn k⟫ := by
  have hev : T (hT.eigenvectorBasis hn k) = hT.eigenvalues hn k • hT.eigenvectorBasis hn k :=
    Module.End.HasUnifEigenvector.apply_eq_smul (hT.hasEigenvector_eigenvectorBasis hn k)
  rw [hev, inner_smul_left, real_inner_self_eq_norm_sq]
  rw [(hT.eigenvectorBasis hn).norm_eq_one k]
  simp

/-- **Lemme d'intersection de dimensions** : si `finrank V + finrank W > finrank E`, alors `V ⊓ W`
est non trivial. C'est le cœur du min-max (Courant–Fischer) : un sous-espace de dimension `k+1`
rencontre tout sous-espace de codimension `k`. -/
lemma finrank_inf_pos_of_lt_finrank_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V W : Submodule ℝ E)
    (h : Module.finrank ℝ E < Module.finrank ℝ ↥V + Module.finrank ℝ ↥W) :
    0 < Module.finrank ℝ ↥(V ⊓ W) := by
  have hsup : Module.finrank ℝ ↥(V ⊔ W) ≤ Module.finrank ℝ E := Submodule.finrank_le (V ⊔ W)
  have hformula := Submodule.finrank_sup_add_finrank_inf_eq V W
  omega

/-- **Courant–Fischer (min-max, direction « ≤ »)** : pour tout sous-espace `V` de dimension
`k+1`, il existe `x ∈ V`, `x ≠ 0`, tel que `⟪T x, x⟫ ≤ λ_k · ‖x‖²`. C'est-à-dire
`λ_k ≥ min_{x ∈ V\{0}} ⟪T x, x⟫/‖x‖²` — la borne inférieure de `λ_k` par sous-espace-test. -/
theorem exists_le_eigenvalue_of_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n)
    {k : ℕ} (hk : k < n) (V : Submodule ℝ E)
    (hV : Module.finrank ℝ ↥V = k + 1) :
    ∃ x ∈ V, x ≠ 0 ∧ ⟪T x, x⟫ ≤ hT.eigenvalues hn ⟨k, hk⟩ * ‖x‖ ^ 2 := by
  let tailMap : Fin (n - k) → E := fun j => hT.eigenvectorBasis hn ⟨j.1 + k, by omega⟩
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range tailMap)
  have htail_ortho : Orthonormal ℝ tailMap := by
    refine ⟨?_, ?_⟩
    · intro j
      exact (hT.eigenvectorBasis hn).norm_eq_one ⟨j.1 + k, by omega⟩
    · intro i j hij
      have hne : (⟨i.1 + k, by omega⟩ : Fin n) ≠ ⟨j.1 + k, by omega⟩ := by
        intro h
        apply hij
        apply Fin.ext
        have hval : i.1 + k = j.1 + k := by simpa using congrArg Fin.val h
        omega
      exact (hT.eigenvectorBasis hn).orthonormal.2 hne
  have hW_finrank : Module.finrank ℝ ↥W = n - k := by
    dsimp [W]
    simpa using finrank_span_eq_card htail_ortho.linearIndependent
  have hsum : Module.finrank ℝ E < Module.finrank ℝ ↥V + Module.finrank ℝ ↥W := by
    rw [hV, hW_finrank, hn]
    omega
  have hinf : 0 < Module.finrank ℝ ↥(V ⊓ W) := finrank_inf_pos_of_lt_finrank_add V W hsum
  have hne_bot : (V ⊓ W) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hinf
    rw [finrank_bot] at hinf
    exact (lt_irrefl _) hinf
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨x, hx, hxne⟩
  have hxV : x ∈ V := (Submodule.mem_inf.mp hx).1
  have hxW : x ∈ W := (Submodule.mem_inf.mp hx).2
  have hx_orth : ∀ i : Fin n, (i : ℕ) < k → ⟪x, hT.eigenvectorBasis hn i⟫ = 0 := by
    intro i hi
    have hx_span := Submodule.mem_span.mp hxW
    have hx_in : x ∈ (Submodule.span ℝ ({hT.eigenvectorBasis hn i} : Set E))ᗮ := by
      apply hx_span
      rintro y ⟨j, rfl⟩
      apply (Submodule.mem_orthogonal (Submodule.span ℝ ({hT.eigenvectorBasis hn i} : Set E)) (tailMap j)).mpr
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, hc⟩
      rw [← hc, inner_smul_left]
      have hne : (⟨j.1 + k, by omega⟩ : Fin n) ≠ i := by
        intro h
        have hval : j.1 + k = (i : ℕ) := by simpa using congrArg Fin.val h
        omega
      have hz0 : ⟪hT.eigenvectorBasis hn i, tailMap j⟫ = 0 := by
        calc
          ⟪hT.eigenvectorBasis hn i, tailMap j⟫ = ⟪tailMap j, hT.eigenvectorBasis hn i⟫ :=
            real_inner_comm _ _
          _ = 0 := by simpa [tailMap] using (hT.eigenvectorBasis hn).orthonormal.2 hne
      rw [hz0, mul_zero]
    have horth := (Submodule.mem_orthogonal (Submodule.span ℝ ({hT.eigenvectorBasis hn i} : Set E)) x).mp hx_in
    have hz : ⟪hT.eigenvectorBasis hn i, x⟫ = 0 :=
      horth (hT.eigenvectorBasis hn i) (Submodule.mem_span_singleton_self _)
    simpa [real_inner_comm] using hz
  exact ⟨x, hxV, hxne, inner_apply_inner_self_le_eigenvalue_of_orthogonal_head T hT hn hk x hx_orth⟩

/-! ### Borne du fondamental (min-max au niveau du bas du spectre) -/

/-- **Min-max : le bas du spectre minore le quotient de Rayleigh.** Pour un opérateur
symétrique `T` sur un espace de dimension `n ≥ 1` (valeurs propres triées **décroissantes**,
donc `λ_{n−1} = λ_min`), on a `λ_min · ‖x‖² ≤ ⟪T x, x⟫` pour **tout** `x`.

C'est la borne de Rayleigh–Ritz au niveau du **fondamental** : le quotient de Rayleigh d'un
vecteur quelconque est ≥ à la plus petite valeur propre. C'est le cœur variationnel derrière
`E2bErrorControl.excess_nonneg` (`excess = positiveEnergy − minPositiveEnergy ≥ 0`) : une fois
`minPositiveEnergy` défini comme le bas du spectre de `P_λ` et `positiveEnergy` comme le quotient
de Rayleigh `⟪P_λ k_λ, k_λ⟫`, cette inégalité donne `minPositiveEnergy ≤ positiveEnergy`.

Preuve : instance de `eigenvalue_mul_norm_sq_le_inner_apply_inner_self_of_orthogonal_tail` avec
`k = n − 1`, pour laquelle l'hypothèse d'orthogonalité `∀ i, n−1 < i → ⟪x, e_i⟫ = 0` est vide
(aucun `i < n` ne vérifie `n−1 < i`). 0 `sorry`, 0 `axiom`. -/
theorem min_eigenvalue_mul_norm_sq_le_inner_apply_inner_self
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n)
    (hn0 : 0 < n) (x : E) :
    hT.eigenvalues hn ⟨n - 1, by omega⟩ * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  refine eigenvalue_mul_norm_sq_le_inner_apply_inner_self_of_orthogonal_tail T hT hn
    (by omega : n - 1 < n) x ?_
  intro i hi
  have hil : (i : ℕ) < n := i.isLt
  omega

