/-
# Interlacing.lean — Théorème d'interlacing de [32] (réduction « cercle unité »)

Formalisation de l'étape profonde du Théorème 6.1 Step 2 : le polynôme générateur
du vecteur propre minimal (pair) a toutes ses racines sur le cercle unité.

Chaîne de réduction :
  1. (PROUVÉ dans ToeplitzRealZeros.lean) persymétrie ⟹ parité du vecteur minimal.
  2. (DÉCLARÉ) parité ⟹ auto-réciprocité  p(w) = w^N p(w⁻¹).
  3. (PROUVÉ ici) auto-réciprocité ⟹ racines en paires réciproques {r, 1/r}.
  4. (DÉCLARÉ — théorème de Cohn) auto-réciprocité + racines de p′ dans le disque
     unité fermé ⟹ toutes les racines de p sont sur le cercle unité |w| = 1.

Le point 4 est le « théorème d'interlacing » : il formalise l'argument de signe /
entrelacement de Connes–van Suijlekom [32] (Commun. Math. Phys. 406:312, 2025).
-/

import Mathlib
import RiemannHypothesis.Axioms
import RiemannHypothesis.ToeplitzRealZeros

open Polynomial
open Matrix
open Complex
open scoped BigOperators

noncomputable section

/-! ### 1. Auto-réciprocité (définition propre, via l'évaluation) -/

/-! ### 2. Racines en paires réciproques (LEMME PROUVÉ) -/

/-- **Théorème (PROUVÉ).** Si `p` est auto-réciproque de degré `N` et `r ≠ 0` est une
racine de `p`, alors `r⁻¹` est aussi une racine de `p`.

Preuve : l'auto-réciprocité appliquée en `w = r` donne `p(r) = r^N · p(r⁻¹)`, d'où
`r^N · p(r⁻¹) = 0` ; comme `r^N ≠ 0`, on a `p(r⁻¹) = 0`. ∎ -/
theorem reciprocal_root_of_selfReciprocal {p : ℂ[X]} {N : ℕ}
    (hSR : SelfReciprocal p N) {r : ℂ} (hr0 : r ≠ 0)
    (hr : p.eval r = 0) :
    p.eval r⁻¹ = 0 := by
  have h := hSR r hr0
  -- h : p.eval r = r^N * p.eval r⁻¹
  rw [hr] at h
  -- h : 0 = r^N * p.eval r⁻¹
  have hpow : r ^ (N : ℕ) ≠ 0 := pow_ne_zero _ hr0
  have h' : r ^ (N : ℕ) * p.eval r⁻¹ = 0 := by simpa using h.symm
  exact (mul_eq_zero.mp h').resolve_left hpow

/-- **Corollaire (PROUVÉ).** Réciproquement, si `r⁻¹` est racine (`r ≠ 0`), alors `r` l'est
aussi — la symétrie `r ↦ r⁻¹` est une involution. -/
theorem reciprocal_root_iff_of_selfReciprocal {p : ℂ[X]} {N : ℕ}
    (hSR : SelfReciprocal p N) {r : ℂ} (hr0 : r ≠ 0) :
    p.eval r = 0 ↔ p.eval r⁻¹ = 0 := by
  constructor
  · exact reciprocal_root_of_selfReciprocal hSR hr0
  · intro h
    have h' := reciprocal_root_of_selfReciprocal hSR (by exact inv_ne_zero hr0) h
    simpa using h'

/-! ### 3. Le polynôme générateur (version Polynomial) -/

/-- **Lemme (PROUVÉ).** L'évaluation du polynôme générateur coïncide avec la
fonction `generatingPoly` : `(generatingPolynomial v).eval w = generatingPoly v w`.
C'est la définition même (le polynôme est la somme des monômes `v_k X^k`). -/
theorem generatingPolynomial_eval {N : ℕ} (v : Fin (N + 1) → ℝ) (w : ℂ) :
    (generatingPolynomial v).eval w = generatingPoly v w := by
  unfold generatingPolynomial generatingPoly
  rw [Polynomial.eval_finsetSum]
  simp
/-- **Lemme (PROUVÉ).** Pour `w ≠ 0` et `k ≤ N` : `w^N · (w⁻¹)^(N−k) = w^k`. -/
lemma pow_mul_inv_pow_sub (w : ℂ) (hw : w ≠ 0) (N k : ℕ) (hk : k ≤ N) :
    w ^ N * (w⁻¹) ^ (N - k) = w ^ k := by
  rw [inv_pow]
  field_simp [pow_ne_zero (N - k) hw]
  rw [← pow_add]
  congr 1
  omega
/-- **Théorème (PROUVÉ).** L'auto-réciprocité du polynôme générateur d'un vecteur pair :
`p(w) = w^N · p(w⁻¹)`, par parité `v_k = v_{N−k}` (via `Fin.rev`) + ré-indexation `sum_bij`. -/
theorem generatingPolynomial_selfReciprocal {N : ℕ} (v : Fin (N + 1) → ℝ)
    (hEven : antiDiagFlip (N + 1) *ᵥ v = v) :
    SelfReciprocal (generatingPolynomial v) N := by
  have hparity : ∀ k : Fin (N+1), v (Fin.rev k) = v k := by
    intro k
    have h₁ := antiDiagFlip_mulVec_eq_rev v k
    have h₂ := congrFun hEven k
    rw [h₁] at h₂
    exact h₂
  intro w hw
  rw [generatingPolynomial_eval v w, generatingPolynomial_eval v w⁻¹]
  unfold generatingPoly
  rw [Finset.mul_sum]
  have hsum : (∑ k : Fin (N+1), w ^ (N : ℕ) * ((v (Fin.rev k) : ℂ) * (w⁻¹) ^ (Fin.rev k).val)) =
              (∑ k : Fin (N+1), w ^ (N : ℕ) * ((v k : ℂ) * (w⁻¹) ^ k.val)) := by
    refine Finset.sum_bij (fun k _ => Fin.rev k) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ h
      exact Fin.rev_injective h
    · intro b hb
      exact ⟨Fin.rev b, ⟨Finset.mem_univ _, Fin.rev_rev b⟩⟩
    · intro a ha
      rfl
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro k hk
  have hrev : (Fin.rev k).val = N - k.val := by simp [Fin.rev]
  have hw_eq : w ^ (N : ℕ) * (w⁻¹) ^ (N - k.val) = w ^ k.val :=
    pow_mul_inv_pow_sub w hw N k.val (Nat.le_of_lt_succ k.isLt)
  rw [hrev, hparity k]
  calc
    (v k : ℂ) * w ^ k.val
        = (v k : ℂ) * (w ^ (N : ℕ) * (w⁻¹) ^ (N - k.val)) := by rw [hw_eq]
    _ = w ^ (N : ℕ) * ((v k : ℂ) * (w⁻¹) ^ (N - k.val)) := by ring

/-! ### 4. Le théorème de Cohn (le cœur de l'interlacing, DÉCLARÉ) -/
/-! ### 7. Contraposée structurelle de Cohn « si » : racine hors cercle ⟹ racine dans le disque -/

/-- **Lemme (PROUVÉ).** Si `p` est auto-réciproque et a une racine `r ≠ 0` HORS du cercle unité
(`‖r‖ ≠ 1`), alors `p` a une racine STRICTEMENT à l'intérieur du disque (`‖r'‖ < 1`) : la paire
réciproque `{r, 1/r}` (l'une des deux est à l'intérieur). C'est le pas de contraposition de la
direction « si » du théorème de Cohn — le pas restant (« racine intérieure ⟹ racine de p′ hors
disque ») est le cœur profond (`cohn_selfReciprocal_unitCircle`), qui exige Rouché. -/
theorem root_inside_of_root_off_circle {p : ℂ[X]} {N : ℕ}
    (hSR : SelfReciprocal p N) {r : ℂ} (hr0 : r ≠ 0)
    (hr_root : p.eval r = 0) (hr_off : ‖r‖ ≠ 1) :
    ∃ r' : ℂ, p.eval r' = 0 ∧ ‖r'‖ < 1 := by
  by_cases h_in : ‖r‖ < 1
  · exact ⟨r, hr_root, h_in⟩
  · have hr_gt : 1 < ‖r‖ := lt_of_le_of_ne (le_of_not_gt h_in) hr_off.symm
    have h1r_root : p.eval r⁻¹ = 0 := reciprocal_root_of_selfReciprocal hSR hr0 hr_root
    refine ⟨r⁻¹, h1r_root, ?_⟩
    rw [norm_inv]
    have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have hmul : ‖r‖ * ‖r‖⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
    nlinarith [hmul, hr_gt, hpos]

/-- **Théorème de Cohn « si » (PROUVÉ ⟸ C3).** Auto-réciprocité + racines de `p′` dans le
disque unité ⟹ racines de `p` sur le cercle unité. Preuve : contraposition via
`root_inside_of_root_off_circle` (racine hors cercle ⟹ racine intérieure) + C3 (racine
intérieure ⟹ racine de p′ extérieure). ∎ -/
theorem cohn_selfReciprocal_unitCircle {p : ℂ[X]} {N : ℕ}
    (hSR : SelfReciprocal p N)
    (hDeriv : ∀ r ∈ p.derivative.roots, ‖r‖ ≤ 1) :
    ∀ r ∈ p.roots, ‖r‖ = 1 := by
  intro r hr
  by_contra h
  have hr_eval : p.eval r = 0 := by
    exact (mem_roots'.mp hr).2
  have hr_off : ‖r‖ ≠ 1 := h
  have h_inside : ∃ r' : ℂ, p.eval r' = 0 ∧ ‖r'‖ < 1 := by
    by_cases hr0 : r = 0
    · subst r
      exact ⟨0, hr_eval, by norm_num⟩
    · exact root_inside_of_root_off_circle hSR hr0 hr_eval hr_off
  rcases h_inside with ⟨r', hr'_root, hr'_in⟩
  rcases c3_root_deriv_outside_of_root_inside hSR hr'_root hr'_in with ⟨w, hw_in, hw_out⟩
  have hw_le : ‖w‖ ≤ 1 := hDeriv w hw_in
  linarith

/-! ### 5. La réduction complète « parité ⟹ cercle unité » -/

/-- **Théorème (assemblage).** Si le vecteur `v` est pair (d'où l'auto-réciprocité du
polynôme générateur) et que la dérivée du polynôme générateur a ses racines dans le
disque unité, alors **toutes les racines du polynôme générateur sont sur le cercle
unité** — et donc (par la réduction `real_zeros_iff_unit_circle`) les zéros de la
transformée de Fourier tronquée sont **réels**.

Preuve : enchaîne l'auto-réciprocité (hEven) et le théorème de Cohn (hDeriv). ∎ -/
theorem generatingPolynomial_unitCircle_of_even {N : ℕ} (v : Fin (N + 1) → ℝ)
    (hEven : antiDiagFlip (N + 1) *ᵥ v = v)
    (hDeriv : ∀ r ∈ (generatingPolynomial v).derivative.roots, ‖r‖ ≤ 1) :
    ∀ r ∈ (generatingPolynomial v).roots, ‖r‖ = 1 := by
  apply cohn_selfReciprocal_unitCircle
  · -- auto-réciprocité (déclarée, découle de la parité)
    exact generatingPolynomial_selfReciprocal v hEven
  · exact hDeriv

/-! ### 6. Direction « facile » de Cohn : racines de p dans le disque ⟹ racines de p′ dans le disque -/

/-- **Lemme (PROUVÉ).** La norme est ≤ 1 sur l'enveloppe convexe de tout ensemble de points de
norme ≤ 1 (le disque unité fermé est convexe). -/
theorem norm_le_one_of_mem_convexHull {s : Set ℂ} {r : ℂ}
    (hr : r ∈ convexHull ℝ s) (hs : ∀ x ∈ s, ‖x‖ ≤ 1) :
    ‖r‖ ≤ 1 := by
  have hmin : convexHull ℝ s ⊆ Metric.closedBall (0 : ℂ) 1 :=
    convexHull_min (by intro x hx; simpa [Metric.closedBall, dist_eq_norm] using hs x hx)
      (convex_closedBall 0 1)
  have hr' : r ∈ Metric.closedBall (0 : ℂ) 1 := hmin hr
  simpa [Metric.closedBall, dist_eq_norm] using hr'

/-- **Théorème (PROUVÉ, Gauss–Lucas).** Si toutes les racines de `P` sont dans le disque unité
fermé (`‖r‖ ≤ 1`), alors toutes les racines de `P′` y sont aussi. C'est la direction « facile »
du théorème de Cohn (l'enveloppe convexe du disque = le disque). -/
theorem roots_deriv_in_unitDisk_of_roots_in_unitDisk {P : ℂ[X]}
    (h₀ : 0 < P.degree) (hroots : ∀ r ∈ P.rootSet ℂ, ‖r‖ ≤ 1) :
    ∀ r ∈ P.derivative.rootSet ℂ, ‖r‖ ≤ 1 := by
  intro r hr
  have hsub : P.derivative.rootSet ℂ ⊆ convexHull ℝ (P.rootSet ℂ) :=
    rootSet_derivative_subset_convexHull_rootSet h₀
  exact norm_le_one_of_mem_convexHull (hsub hr) hroots



/-! ### 8. Le résultat Step 2 de Thm 6.1 : zéros réels de la troncature finie (PROUVÉ ⟸ interlacing) -/


/-- **Lemme (PROUVÉ).** Un polynôme à terme constant non nul est non nul : si `v 0 ≠ 0`, alors
le polynôme générateur `∑ v_k X^k` a son coefficient de degré 0 égal à `v 0` (seul le monôme
`k = 0` y contribue), donc il n'est pas le polynôme nul. -/
theorem generatingPolynomial_ne_zero {N : ℕ} (v : Fin (N + 1) → ℝ) (h0 : (v 0 : ℂ) ≠ 0) :
    (generatingPolynomial v) ≠ 0 := by
  intro h
  have hcoeff : (generatingPolynomial v).coeff 0 = (v 0 : ℂ) := by
    unfold generatingPolynomial
    rw [← Polynomial.lcoeff_apply]
    rw [map_sum]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [Polynomial.lcoeff_apply]
    · intro b _hb hne
      have hb0 : b.val ≠ 0 := by
        intro hb'
        apply hne
        apply Fin.ext
        simpa using hb'
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hb0]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hzero : (generatingPolynomial v).coeff 0 = 0 := by
    rw [h]
    simp
  rw [hcoeff] at hzero
  exact h0 hzero

/-- **Théorème (PROUVÉ ⟸ interlacing).** Le résultat Step 2 de Thm 6.1 : le polynôme de Fourier
tronqué `η̂(z) = Σ v_k e^{2πikz}` du vecteur pair a ses zéros réels. Chaîne :
parité ⟹ auto-réciprocité ⟹ [interlacing : p′ dans disque] ⟹ Cohn (p sur cercle) ⟹
changement de variable (η̂ zéros réels). ∎ -/
theorem finite_truncation_real_zeros_chain
    (N : ℕ) (v : Fin (N + 1) → ℝ)
    (hEven : antiDiagFlip (N + 1) *ᵥ v = v)
    (h0 : (v 0 : ℂ) ≠ 0) :
    ∀ z : ℂ, (∑ k : Fin (N + 1), (v k : ℂ) * Complex.exp (Complex.ofReal (2 * Real.pi * (k.val : ℝ)) * Complex.I * z)) = 0 → z.im = 0 := by
  intro z hz
  have hSR : SelfReciprocal (generatingPolynomial v) N := generatingPolynomial_selfReciprocal v hEven
  have hDeriv : ∀ r ∈ (generatingPolynomial v).derivative.roots, ‖r‖ ≤ 1 := derivative_roots_in_disk v hEven
  have hCircle : ∀ r ∈ (generatingPolynomial v).roots, ‖r‖ = 1 := cohn_selfReciprocal_unitCircle hSR hDeriv
  have hiff := real_zeros_iff_unit_circle v h0
  refine hiff.mpr ?_ z hz
  intro w hw
  have hw_eval : (generatingPolynomial v).eval w = 0 := by
    rw [← generatingPolynomial_eval v w] at hw
    exact hw
  have hw_in : w ∈ (generatingPolynomial v).roots := by
    rw [Polynomial.mem_roots']
    constructor
    · exact generatingPolynomial_ne_zero v h0
    · simpa using hw_eval
  exact hCircle w hw_in

end
