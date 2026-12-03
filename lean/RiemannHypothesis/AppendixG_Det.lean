/-
# AppendixG_Det.lean — annexe G : Lemme E.3.4 (identité de déterminant de rang un)

Formalisation du **Lemme E.3.4** de `proof_en_article.md` :

```
det(D′ − s) = −s · P(s),    P(s) = Σ_k ξ_k ∏_{j≠k} (x_j − s),
```

où `D′ = D − |Dξ⟩⟨η|` est la perturbation de rang un de la matrice diagonale
`D = diag(x)` (l'opérateur sur le quotient `E = ℝⁿ/ℝξ` de E.3.3), et où la
normalisation est `⟨η|ξ⟩ = Σ_k ξ_k = 1`.

Preuve (celle de l'article §E.3.4, mais **sans inverse ni division**) : on
utilise l'identité de déterminant de rang un via l'**adjointe** — valable sur
tout anneau commutatif — puis l'adjointe d'une matrice diagonale. L'énoncé vaut
donc pour **tout** `s` (pas seulement `s ∉ {x_i}`), sur un anneau commutatif
arbitraire (en pratique `α = ℂ`).

| Énoncé | Nom Lean |
|---|---|
| déterminant de rang un via l'adjointe | `det_add_vecMulVec` |
| `det(diagonal(x) − |Dξ⟩⟨η| − s) = −s · P(s)` si `Σξ = 1` | `det_Dp_sub_smul_eq` |
-/

import Mathlib

open Matrix

open scoped BigOperators

noncomputable section

namespace AppendixG

variable {n : ℕ} {α : Type*} [CommRing α]

/-- `P(s) = Σ_k ξ_k ∏_{j ≠ k} (x_j − s)` — le polynôme de degré `n−1` dont les
racines réelles sont l'objet de E.3.5. -/
def P (x ξ : Fin n → α) (s : α) : α :=
  ∑ k : Fin n, ξ k * ∏ j ∈ Finset.univ.erase k, (x j - s)

/-! ## 1. Le déterminant de rang un via l'adjointe (général) -/

/-- La cofactrice de `(i,j)` ne dépend pas de la ligne `i` : remplacer la ligne
`i` par `w` ne change pas `adjugate A j i` (l'entrée `(j,i)` de l'adjointe est la
cofactrice de `(i,j)`, dont le mineur supprime précisément la ligne `i`). -/
lemma adjugate_updateRow_self (A : Matrix (Fin n) (Fin n) α) (i j : Fin n)
    (w : Fin n → α) :
    adjugate (A.updateRow i w) j i = adjugate A j i := by
  simp only [adjugate_apply]
  congr 1
  ext a b
  by_cases h : a = i <;> simp [Matrix.updateRow_apply, h]

/-- **Lemme de déterminant de rang un (via l'adjointe).**

```
det(A + u vᵀ) = det A + u ⬝ᵥ (v ᵥ* adjugate A).
```

Preuve : par `detRowAlternating.map_add_univ`, `det(A + C)` est la somme des
déterminants des matrices obtenues en remplaçant un sous-ensemble des lignes par
celles de `C`. Pour `C = u vᵀ` (ligne `i` = `u i • v`), deux remplacements
distincts donnent deux lignes proportionnelles, donc un déterminant nul ; il ne
reste que « aucune ligne » (`det A`) et « une ligne `i` »
(`u i · det(A.updateRow i v)`), et `det(A.updateRow i v) = (v ᵥ* adjugate A) i`
par le développement de Laplace. -/
theorem det_add_vecMulVec (A : Matrix (Fin n) (Fin n) α) (u v : Fin n → α) :
    (A + vecMulVec u v).det = A.det + u ⬝ᵥ (v ᵥ* adjugate A) := by
  classical
  let C : Matrix (Fin n) (Fin n) α := vecMulVec u v
  have hC : ∀ i : Fin n, C i = u i • v := by
    intro i
    ext j
    simp [C, vecMulVec_apply, smul_eq_mul]
  let F : Finset (Fin n) → α := fun s => det (fun i j => if i ∈ s then C i j else A i j)
  -- 1. l'expansion multilinéaire
  have hexp : (A + C).det = ∑ s : Finset (Fin n), F s := by
    have h := detRowAlternating.map_add_univ
      (m := fun i => C i) (m' := fun i => A i)
    calc (A + C).det = detRowAlternating (A + C) := rfl
      _ = detRowAlternating (fun i => C i + A i) := by
            congr 1
            ext i j
            apply add_comm
      _ = ∑ s : Finset (Fin n), detRowAlternating (s.piecewise (fun i => C i) (fun i => A i)) := h
      _ = ∑ s : Finset (Fin n), F s := by
            apply Finset.sum_congr rfl
            intro s _
            dsimp [F]
            congr 1
            ext i j
            by_cases h : i ∈ s <;> simp [Finset.piecewise, h]
  -- 2. le terme « aucune ligne »
  have hF0 : F ∅ = A.det := by
    dsimp [F]
  -- 3. `det(A.updateRow i v) = (v ᵥ* adjugate A) i`
  have hdet_updateRow : ∀ i : Fin n, det (A.updateRow i v) = (v ᵥ* adjugate A) i := by
    intro i
    rw [det_eq_sum_mul_adjugate_row (A.updateRow i v) i]
    apply Finset.sum_congr rfl
    intro j hj
    rw [adjugate_updateRow_self A i j v]
    simp [Matrix.updateRow_apply]
  -- 4. le terme « une ligne i »
  have hF1 : ∀ i : Fin n, F ({i} : Finset (Fin n)) = u i * (v ᵥ* adjugate A) i := by
    intro i
    change det (fun a b => if a ∈ ({i} : Finset (Fin n)) then C a b else A a b)
        = u i * (v ᵥ* adjugate A) i
    have h1 : (fun a b => if a ∈ ({i} : Finset (Fin n)) then C a b else A a b)
        = A.updateRow i (C i) := by
      ext a b
      by_cases h : a = i <;> simp [Matrix.updateRow_apply, Finset.mem_singleton, h]
    rw [h1, hC i, det_updateRow_smul, hdet_updateRow]
  -- 5. « deux lignes ou plus » ⟹ nul
  have hFbig : ∀ s : Finset (Fin n), 2 ≤ s.card → F s = 0 := by
    intro s hs
    rcases (Finset.one_lt_card_iff.mp (by omega : 1 < s.card)) with ⟨i, j, hi, hj, hij⟩
    let M : Matrix (Fin n) (Fin n) α := fun a b => if a ∈ s then C a b else A a b
    have hMi : M i = u i • v := by
      ext b
      simp [M, hi, hC i, smul_eq_mul]
    have hMj : M j = u j • v := by
      ext b
      simp [M, hj, hC j, smul_eq_mul]
    have hMi' : M.updateRow i (u i • v) = M := by
      simpa [hMi] using Matrix.updateRow_eq_self M i
    have hMj' : (M.updateRow i v).updateRow j (u j • v) = M.updateRow i v := by
      have hrowj : (M.updateRow i v) j = u j • v := by
        ext b
        by_cases hji : j = i
        · exact (hij hji.symm).elim
        · simp [Matrix.updateRow_apply, hji, hMj, smul_eq_mul]
      simpa [hrowj] using Matrix.updateRow_eq_self (M.updateRow i v) j
    have hzero : det ((M.updateRow i v).updateRow j v) = 0 := by
      refine det_zero_of_row_eq hij ?_
      ext b
      simp [Matrix.updateRow_apply, hij]
    have hstep1 : det M = u i * det (M.updateRow i v) := by
      have h := det_updateRow_smul (M.updateRow i v) i (u i) v
      simpa [Matrix.updateRow_apply, hMi'] using h
    have hstep2 : det (M.updateRow i v) = u j * det ((M.updateRow i v).updateRow j v) := by
      have h := det_updateRow_smul ((M.updateRow i v).updateRow j v) j (u j) v
      simpa [Matrix.updateRow_apply, hMj'] using h
    calc F s = det M := rfl
      _ = u i * u j * det ((M.updateRow i v).updateRow j v) := by
            rw [hstep1, hstep2]
            ring
      _ = 0 := by rw [hzero, mul_zero]
  -- 6. l'effondrement de la somme
  have hcollapse : (∑ s : Finset (Fin n), F s) = A.det + u ⬝ᵥ (v ᵥ* adjugate A) := by
    classical
    have hle : (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ 1), F s)
        = F ∅ + ∑ i : Fin n, F ({i} : Finset (Fin n)) := by
      have hsingleton : (∑ i : Fin n, F ({i} : Finset (Fin n)))
          = ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = 1), F s := by
        refine Finset.sum_bij (fun (i : Fin n) _ => ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_
        · intro i hi
          simp [Finset.card_eq_one.mpr ⟨i, rfl⟩]
        · intro i hi j hj h
          simpa using h
        · intro s hs
          rcases Finset.card_eq_one.mp (by simpa using hs) with ⟨i, rfl⟩
          exact ⟨i, by simp, rfl⟩
        · intro i hi
          rfl
      have hsplit : (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ 1)
          = {∅} ∪ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = 1) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton]
        constructor
        · intro hs
          by_cases h0 : s = ∅
          · exact Or.inl h0
          · right
            have hcard_ne : s.card ≠ 0 := fun hcard => h0 ((Finset.card_eq_zero).mp hcard)
            have : s.card = 1 := by omega
            exact this
        · intro h
          rcases h with h | h
          · subst h
            simp
          · omega
      rw [hsplit, Finset.sum_union]
      · rw [Finset.sum_singleton, ← hsingleton]
      · simp [Finset.disjoint_singleton_left]
    calc (∑ s : Finset (Fin n), F s)
        = (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card ≤ 1), F s)
            + (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => ¬ s.card ≤ 1), F s) := by
              rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun s => s.card ≤ 1) (f := F)]
      _ = (F ∅ + ∑ i : Fin n, F ({i} : Finset (Fin n)))
            + (∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => ¬ s.card ≤ 1), F s) := by
              rw [hle]
      _ = (F ∅ + ∑ i : Fin n, F ({i} : Finset (Fin n))) + 0 := by
              congr 1
              apply Finset.sum_eq_zero
              intro s hs
              exact hFbig s (by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
                omega)
      _ = A.det + u ⬝ᵥ (v ᵥ* adjugate A) := by
              rw [hF0, add_zero]
              congr 1
              calc (∑ i : Fin n, F ({i} : Finset (Fin n)))
                  = ∑ i : Fin n, u i * (v ᵥ* adjugate A) i := by
                        apply Finset.sum_congr rfl
                        intro i _
                        exact hF1 i
                _ = u ⬝ᵥ (v ᵥ* adjugate A) := rfl
  simpa [C] using (hexp.trans hcollapse)

/-! ## 2. Lemme E.3.4 : `det(D′ − s) = −s · P(s)` -/

/-- **Lemme E.3.4 (déterminant de la perturbation de rang un).** Soit
`D = diagonal x` et `D′ = D − |Dξ⟩⟨η|` avec `η = 1`. Sous la normalisation
`Σ_k ξ_k = ⟨η|ξ⟩ = 1`, pour tout `s` :

```
det(D′ − s) = −s · P(s),   P(s) = Σ_k ξ_k ∏_{j ≠ k} (x_j − s).
```

Preuve : `D′ − s = diagonal(x−s) + vecMulVec (−(Dξ)) 1` ; le lemme de rang un
`det_add_vecMulVec` donne `det(D′−s) = ∏(x_j−s) − Σ_i x_i ξ_i ∏_{j≠i}(x_j−s)` ;
l'adjointe d'une matrice diagonale est diagonale ; enfin `Σ ξ = 1` fait sortir le
facteur `−s`. Aucun inverse, aucun cas `s = x_i` à distinguer. -/
theorem det_Dp_sub_smul_eq (x ξ : Fin n → α) (s : α) (hsum : (∑ i : Fin n, ξ i) = 1) :
    ((diagonal x - vecMulVec (diagonal x *ᵥ ξ) (1 : Fin n → α)) - s • (1 : Matrix (Fin n) (Fin n) α)).det
      = -s * P x ξ s := by
  classical
  let a : Fin n → α := fun i => x i - s
  have hdiag_mulVec : ∀ i : Fin n, (diagonal x *ᵥ ξ) i = x i * ξ i := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hA : diagonal x - s • (1 : Matrix (Fin n) (Fin n) α) = diagonal a := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [a, Matrix.diagonal, Matrix.smul_apply]
    · simp [a, Matrix.diagonal, Matrix.smul_apply, h]
  have hmain1 : ((diagonal x - vecMulVec (diagonal x *ᵥ ξ) (1 : Fin n → α)) - s • (1 : Matrix (Fin n) (Fin n) α))
      = diagonal a + vecMulVec (-(diagonal x *ᵥ ξ)) (1 : Fin n → α) := by
    calc ((diagonal x - vecMulVec (diagonal x *ᵥ ξ) 1) - s • 1)
        = (diagonal x - s • 1) - vecMulVec (diagonal x *ᵥ ξ) 1 := by
              ext i j
              simp [Matrix.sub_apply]
              ring
      _ = diagonal a - vecMulVec (diagonal x *ᵥ ξ) 1 := by rw [hA]
      _ = diagonal a + vecMulVec (-(diagonal x *ᵥ ξ)) 1 := by
              ext i j
              simp
              ring
  have hdet := det_add_vecMulVec (diagonal a) (-(diagonal x *ᵥ ξ)) (1 : Fin n → α)
  -- hdet : (diagonal a + vecMulVec (-(diagonal x *ᵥ ξ)) 1).det
  --       = (diagonal a).det + (-(diagonal x *ᵥ ξ)) ⬝ᵥ ((1 : Fin n → α) ᵥ* adjugate (diagonal a))
  have hone : ∀ i : Fin n, ((1 : Fin n → α) ᵥ* diagonal (fun i => ∏ j ∈ Finset.univ.erase i, a j)) i = ∏ j ∈ Finset.univ.erase i, a j := by
    intro i
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hdot : (-(diagonal x *ᵥ ξ)) ⬝ᵥ ((1 : Fin n → α) ᵥ* adjugate (diagonal a))
      = -∑ i : Fin n, x i * ξ i * ∏ j ∈ Finset.univ.erase i, a j := by
    dsimp [dotProduct]
    calc (∑ i : Fin n, (-(diagonal x *ᵥ ξ)) i * ((1 : Fin n → α) ᵥ* adjugate (diagonal a)) i)
        = ∑ i : Fin n, (-(x i * ξ i)) * ∏ j ∈ Finset.univ.erase i, a j := by
              apply Finset.sum_congr rfl
              intro i _
              simp [Pi.neg_apply, hdiag_mulVec i, hone i]
      _ = -∑ i : Fin n, x i * ξ i * ∏ j ∈ Finset.univ.erase i, a j := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
  have hprod_xi : (∏ j : Fin n, a j) = ∑ k : Fin n, ξ k * (x k - s) * ∏ j ∈ Finset.univ.erase k, a j := by
    calc (∏ j : Fin n, a j)
        = (∑ k : Fin n, ξ k) * ∏ j : Fin n, a j := by rw [hsum, one_mul]
      _ = ∑ k : Fin n, ξ k * ∏ j : Fin n, a j := by rw [Finset.sum_mul]
      _ = ∑ k : Fin n, ξ k * (a k * ∏ j ∈ Finset.univ.erase k, a j) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [← Finset.mul_prod_erase (s := Finset.univ) (Finset.mem_univ k) (f := a)]
      _ = ∑ k : Fin n, ξ k * (x k - s) * ∏ j ∈ Finset.univ.erase k, a j := by
              apply Finset.sum_congr rfl
              intro k _
              simp [a]
              ring
  have hkey : (∏ j : Fin n, a j) - ∑ i : Fin n, x i * ξ i * ∏ j ∈ Finset.univ.erase i, a j
      = -s * P x ξ s := by
    calc (∏ j : Fin n, a j) - ∑ i : Fin n, x i * ξ i * ∏ j ∈ Finset.univ.erase i, a j
        = (∑ k : Fin n, ξ k * (x k - s) * ∏ j ∈ Finset.univ.erase k, a j)
            - ∑ i : Fin n, x i * ξ i * ∏ j ∈ Finset.univ.erase i, a j := by rw [hprod_xi]
      _ = ∑ k : Fin n, (ξ k * (x k - s) - x k * ξ k) * ∏ j ∈ Finset.univ.erase k, a j := by
              change (∑ k : Fin n, ξ k * (x k - s) * ∏ j ∈ Finset.univ.erase k, a j)
                  - (∑ k : Fin n, x k * ξ k * ∏ j ∈ Finset.univ.erase k, a j)
                  = ∑ k : Fin n, (ξ k * (x k - s) - x k * ξ k) * ∏ j ∈ Finset.univ.erase k, a j
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro k _
              ring
      _ = ∑ k : Fin n, (-(s * ξ k)) * ∏ j ∈ Finset.univ.erase k, a j := by
              apply Finset.sum_congr rfl
              intro k _
              ring
      _ = -s * (∑ k : Fin n, ξ k * ∏ j ∈ Finset.univ.erase k, a j) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
      _ = -s * P x ξ s := by
              rw [P]
  calc ((diagonal x - vecMulVec (diagonal x *ᵥ ξ) 1) - s • 1).det
      = (diagonal a + vecMulVec (-(diagonal x *ᵥ ξ)) 1).det := by rw [hmain1]
    _ = (diagonal a).det + (-(diagonal x *ᵥ ξ)) ⬝ᵥ ((1 : Fin n → α) ᵥ* adjugate (diagonal a)) := hdet
    _ = (∏ j : Fin n, a j) - ∑ i : Fin n, x i * ξ i * ∏ j ∈ Finset.univ.erase i, a j := by
          rw [Matrix.det_diagonal, hdot]
          ring
    _ = -s * P x ξ s := hkey

end AppendixG
