/-
`BMoins_identite.lean` — identité de SIGNE `|t| − t = 2·max(−t,0)` (ℝ) et corollaire SOMMÉ sur une famille finie
`Σ_{k<N}(|c_k| − c_k) = 2·Σ_{k<N}max(−c_k,0)` — l'objet du trou 2925 (plan `references/plan_trou_Bmoins_2925_C3-15g.md`,
§3 (2)) : `B⁻ := ½(B⁺ − B)` (définition-contrat, `check_H4_Bmoins_exhibition.py`) et la décomposition signée
`B⁺ − B = 2B⁻`. ⛔ AUCUNE coche (règles 3/7) ; REVERSIBLE.
-/
import Mathlib

/-- Identité de signe : pour tout réel `t`, `|t| − t = 2·max(−t,0)`. -/
theorem abs_sub_self_eq_two_mul_max_neg (t : ℝ) : |t| - t = 2 * max (-t) 0 := by
  rcases le_total 0 t with h | h
  · have h' : -t ≤ 0 := by linarith
    rw [abs_of_nonneg h, max_eq_right h']
    ring
  · have h' : 0 ≤ -t := by linarith
    rw [abs_of_nonpos h, max_eq_left h']
    ring

/-- Corollaire SOMMÉ (famille finie `k < N`) : `Σ (|c_k| − c_k) = 2·Σ max(−c_k,0)` — mêmes objets que `B⁺ = B + 2B⁻`. -/
theorem sum_abs_sub_self_eq_two_mul_sum_max_neg {N : ℕ} (c : Fin N → ℝ) :
    ∑ k : Fin N, (|c k| - c k) = 2 * ∑ k : Fin N, max (-(c k)) 0 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => abs_sub_self_eq_two_mul_max_neg (c k)

#print axioms abs_sub_self_eq_two_mul_max_neg
#print axioms sum_abs_sub_self_eq_two_mul_sum_max_neg
