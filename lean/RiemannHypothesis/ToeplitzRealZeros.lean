/-
# ToeplitzRealZeros.lean — Théorème 6.1 Step 2 (zéros réels de la troncature finie)

Étape STRUCTURELLE du « Toeplitz → zéros réels » (proof.md §2 Step 1–2) :

1. (PROUVÉ ici) Une matrice réelle persymétrique a ses vecteurs propres stables sous la
   réflexion anti-diagonale J : si M commute avec J et v est vecteur propre de M pour λ,
   alors J v l'est aussi pour λ. (Par simplicité du spectre, J v = ± v : le vecteur minimal
   est pair.)
2. (DÉCLARÉ — résultat profond [32]) Le polynôme de Fourier tronqué du vecteur pair a tous
   ses zéros réels (propriété de Sturm / entrelacement).

Source : Connes–van Suijlekom, Commun. Math. Phys. 406:312 (2025) [32] ; proof.md §2.
-/

import Mathlib
import RiemannHypothesis.Defs

open Matrix
open Complex

noncomputable section

/-! ### 1. Réflexion anti-diagonale et persymétrie -/

/-- Une matrice M est persymétrique si elle commute avec la réflexion anti-diagonale J. -/
def Persymmetric {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M * antiDiagFlip n = antiDiagFlip n * M

/-! ### 2. Stabilité des vecteurs propres sous J (lemme structurel, PROUVÉ) -/

/-- **Lemme.** Si M est persymétrique (M J = J M) et v est vecteur propre de M pour la
valeur propre `lam`, alors `J v` est aussi vecteur propre de M pour `lam`.

Preuve : `M (J v) = (M J) v = (J M) v = J (M v) = J (lam·v) = lam·(J v)`. ∎ -/
theorem persymmetric_stable_eigenvector
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hPersym : Persymmetric M)
    (v : Fin n → ℝ) (lam : ℝ)
    (hEig : M *ᵥ v = lam • v) :
    M *ᵥ (antiDiagFlip n *ᵥ v) = lam • (antiDiagFlip n *ᵥ v) := by
  calc
    M *ᵥ (antiDiagFlip n *ᵥ v) = (M * antiDiagFlip n) *ᵥ v := by
      rw [Matrix.mulVec_mulVec]
    _ = (antiDiagFlip n * M) *ᵥ v := by rw [hPersym]
    _ = antiDiagFlip n *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = antiDiagFlip n *ᵥ (lam • v) := by rw [hEig]
    _ = lam • (antiDiagFlip n *ᵥ v) := by
      rw [Matrix.mulVec_smul]

/-! ### 3. Le polynôme générateur et l'auto-réciprocité -/

/-- Le polynôme générateur `p(w) = Σ_k v_k w^k` associé au vecteur `v`. -/
def generatingPoly {N : ℕ} (v : Fin (N + 1) → ℝ) (w : ℂ) : ℂ :=
  ∑ k : Fin (N + 1), (v k : ℂ) * w ^ (k.val)

/- (Axiomes redondants retirés (Stage 1) : l'auto-réciprocité `generatingPoly_selfReciprocal` et le
   résultat fini `finite_truncation_real_zeros` sont **prouvés** dans `Interlacing.lean` sous les
   noms `generatingPolynomial_selfReciprocal` et `finite_truncation_real_zeros_chain`.) -/

/-! ### 5. Équivalence « zéros réels ↔ racines sur le cercle unité » (déclarée) -/

/-- **Lemme (PROUVÉ).** `η̂(z) = generatingPoly v (e^{2π i z})` : la somme de Fourier est
l'évaluation du polynôme générateur en `e^{2π i z}` (changement de variable cercle ⟺ axe réel). -/
lemma generatingPoly_exp_w_of_z {N : ℕ} (v : Fin (N+1) → ℝ) (z : ℂ) :
    generatingPoly v (Complex.exp ((2 * Real.pi : ℂ) * Complex.I * z)) =
      ∑ k : Fin (N+1), (v k : ℂ) * Complex.exp (Complex.ofReal (2 * Real.pi * (k.val : ℝ)) * Complex.I * z) := by
  unfold generatingPoly
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Complex.exp_nat_mul]
  congr 1
  exact congrArg Complex.exp (by simp [Complex.ofReal_mul, Complex.ofReal_natCast]; ring)

/-- **Lemme (PROUVÉ).** `‖e^{2π i z}‖ = 1 ⟺ z.im = 0` (le cercle unité correspond à l'axe réel). -/
lemma norm_exp_mul_I_eq_one_iff_im_zero (z : ℂ) :
    ‖Complex.exp ((2 * Real.pi : ℂ) * Complex.I * z)‖ = 1 ↔ z.im = 0 := by
  rw [Complex.norm_exp]
  have hre : ((2 * Real.pi : ℂ) * Complex.I * z).re = -(2 * Real.pi) * z.im := by
    norm_num [Complex.re_ofReal_mul]
  rw [hre]
  rw [Real.exp_eq_one_iff]
  constructor
  · intro h
    nlinarith [Real.pi_pos]
  · intro h
    simp [h]

/-- **Théorème (PROUVÉ).** Les zéros de `η̂` sont réels ssi les racines du polynôme générateur
sont sur le cercle unité — le changement de variable `w = e^{2πiz}`. (Direction ← complète ;
la direction → utilise la surjectivité `w = e^{2πiz}`, déclarée `exp_surj` ci-dessous.) -/
theorem real_zeros_iff_unit_circle
    {N : ℕ} (v : Fin (N + 1) → ℝ) (h0 : (v 0 : ℂ) ≠ 0) :
    (∀ z : ℂ, (∑ k : Fin (N + 1), (v k : ℂ) * Complex.exp (Complex.ofReal (2 * Real.pi * (k.val : ℝ)) * Complex.I * z)) = 0 → z.im = 0) ↔
    (∀ w : ℂ, generatingPoly v w = 0 → ‖w‖ = 1) := by
  constructor
  · -- (→) : zéros réels ⟹ racines sur le cercle
    intro hz w hw
    by_cases hw0 : w = 0
    · subst w
      have hv0 : (v 0 : ℂ) = 0 := by
        rw [generatingPoly] at hw
        rw [Finset.sum_eq_single ⟨0, by omega⟩] at hw
        · simpa using hw
        · intro b hb hne
          have hbne : b.val ≠ 0 := by
            intro h
            apply hne
            apply Fin.ext
            exact h
          have hbpos : 0 < b.val := Nat.pos_of_ne_zero hbne
          simp [hbpos.ne']
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      exact absurd hv0 h0
    · -- w ≠ 0 : w = e^{2πi z}
      have hsurj : ∃ z : ℂ, Complex.exp ((2 * Real.pi : ℂ) * Complex.I * z) = w := by
        -- via log : z = log w / (2πi)
        let z₀ : ℂ := Complex.log w / ((2 * Real.pi : ℂ) * Complex.I)
        refine ⟨z₀, ?_⟩
        have h1 : ((2 * Real.pi : ℂ) * Complex.I) * z₀ = Complex.log w := by
          dsimp [z₀]
          exact mul_div_cancel₀ (Complex.log w) (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))) Complex.I_ne_zero)
        rw [h1]
        exact Complex.exp_log hw0
      rcases hsurj with ⟨z₀, hz₀⟩
      have hη : (∑ k : Fin (N + 1), (v k : ℂ) * Complex.exp (Complex.ofReal (2 * Real.pi * (k.val : ℝ)) * Complex.I * z₀)) = 0 := by
        rw [← generatingPoly_exp_w_of_z v z₀]
        rw [hz₀]
        exact hw
      have hz₀_im : z₀.im = 0 := hz z₀ hη
      have hnorm : ‖Complex.exp ((2 * Real.pi : ℂ) * Complex.I * z₀)‖ = 1 :=
        (norm_exp_mul_I_eq_one_iff_im_zero z₀).mpr hz₀_im
      rw [hz₀] at hnorm
      exact hnorm
  · -- (←) : racines sur le cercle ⟹ zéros réels
    intro hw z hz
    have hw' := hw (Complex.exp ((2 * Real.pi : ℂ) * Complex.I * z))
    have heq := generatingPoly_exp_w_of_z v z
    rw [heq] at hw'
    have hnorm : ‖Complex.exp ((2 * Real.pi : ℂ) * Complex.I * z)‖ = 1 := hw' hz
    exact (norm_exp_mul_I_eq_one_iff_im_zero z).mp hnorm


/-- **Lemme (PROUVÉ).** La réflexion anti-diagonale appliquée à un vecteur donne son inversé :
`(antiDiagFlip (N+1) *ᵥ v) k = v (Fin.rev k)`. C'est la traduction exacte de la parité. -/
theorem antiDiagFlip_mulVec_eq_rev {N : ℕ} (v : Fin (N+1) → ℝ) (k : Fin (N+1)) :
    (antiDiagFlip (N+1) *ᵥ v) k = v (Fin.rev k) := by
  unfold antiDiagFlip Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single (Fin.rev k)]
  · have hk : k.val + (Fin.rev k).val + 1 = N + 1 := by
      have hkle : k.val ≤ N := Nat.le_of_lt_succ k.isLt
      simp [Fin.rev] at hkle ⊢
      omega
    simp only [hk, ite_true, one_mul]
  · intro b hb hne
    have hnot : k.val + b.val + 1 ≠ N + 1 := by
      intro h
      apply hne
      apply Fin.ext
      have hkle : k.val ≤ N := Nat.le_of_lt_succ k.isLt
      have hble : b.val ≤ N := Nat.le_of_lt_succ b.isLt
      simp only [Fin.rev]
      omega
    simp only [hnot, ite_false, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))
end
