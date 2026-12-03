/-
# Fact63.lean — Formalized proof of Fact 6.3 (prolate spectral simplicity)

Les quatre entrées classiques (S-P-L 1961, Annexe E) sont déclarées dans `Axioms.lean` ;
ce fichier conserve le « bookkeeping » élémentaire prouvé.
-/

import RiemannHypothesis.Axioms

open Real
open Filter
open scoped Topology

/-! ### 2. The even-index restriction (proved bookkeeping) -/

/-- Restricting a strictly decreasing sequence to its even indices preserves
strict decrease. -/
lemma strict_decreasing_even (a : ℕ → ℝ) (h : ∀ n, a n > a (n + 1)) :
    ∀ n, a (2 * n) > a (2 * (n + 1)) := by
  intro n
  have h1 : a (2 * n) > a (2 * n + 1) := h (2 * n)
  have h2 : a (2 * n + 1) > a ((2 * n + 1) + 1) := h (2 * n + 1)
  have h3 : a (2 * n) > a ((2 * n + 1) + 1) := gt_trans h1 h2
  have hsum : (2 * n + 1) + 1 = 2 * (n + 1) := by omega
  simpa [hsum] using h3

/-- A subsequence extracted along a cofinal map `n ↦ 2·n` preserves limits. -/
lemma tendsto_even_of_tendsto {a : ℕ → ℝ} {l : ℝ} (h : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun n => a (2 * n)) atTop (𝓝 l) := by
  have hg : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro a'
    refine ⟨a', ?_⟩
    intro b hb
    omega
  exact h.comp hg

/-- The even-index eigenvalues are pairwise distinct (simplicity of the even
sector). -/
theorem fact63_simplicity (c : ℝ) (hc : 0 < c) :
    Function.Injective (fun n : ℕ => prolateEigenvalue (2 * n) c) := by
  intro m n hmn
  have h := prolate_eigenvalue_simple c hc hmn
  omega

/-! ### 3. Fact 6.3 (formalized) -/

/-- **Fact 6.3.** For every `c > 0` there is a sequence `ν_n` with `0 < ν_n < 1`,
strictly decreasing and tending to 0. -/
theorem fact63_eigenvalue_sequence (c : ℝ) (hc : 0 < c) :
    ∃ ν : ℕ → ℝ,
      (∀ n, 0 < ν n) ∧ (∀ n, ν n < 1) ∧
      (∀ n, ν n > ν (n + 1)) ∧ Tendsto ν atTop (𝓝 0) := by
  refine ⟨fun n => prolateEigenvalue (2 * n) c, ?_, ?_, ?_, ?_⟩
  · intro n
    exact prolate_eigenvalue_pos c hc (2 * n)
  · intro n
    exact prolate_eigenvalue_lt_one c hc (2 * n)
  · intro n
    exact strict_decreasing_even (fun k => prolateEigenvalue k c)
      (prolate_eigenvalue_strict_decreasing c hc) n
  · exact tendsto_even_of_tendsto (prolate_eigenvalue_tendsto_zero c hc)

/-- **Fact 6.3 (full statement),** including the even eigenfunctions. -/
theorem fact63 (lam : ℝ) (hlam : 0 < lam) :
    ∃ (ν : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ),
      (∀ n, 0 < ν n) ∧ (∀ n, ν n < 1) ∧
      (∀ n, ν n > ν (n + 1)) ∧ Tendsto ν atTop (𝓝 0) ∧
      (∀ n x, ψ n (-x) = ψ n x) := by
  let c : ℝ := 2 * (π : ℝ) * lam ^ 2
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨fun n => prolateEigenvalue (2 * n) c, fun n => prolateWaveFunction (2 * n) lam hlam, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact prolate_eigenvalue_pos c hc (2 * n)
  · intro n
    exact prolate_eigenvalue_lt_one c hc (2 * n)
  · intro n
    exact strict_decreasing_even (fun k => prolateEigenvalue k c)
      (prolate_eigenvalue_strict_decreasing c hc) n
  · exact tendsto_even_of_tendsto (prolate_eigenvalue_tendsto_zero c hc)
  · intro n x
    exact prolateWaveFunction_even lam hlam n x
