import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lipschitz continuity under constraints -/
theorem Lipschitz_Contraint (g : E → ℝ) (c₀ : ℝ) (h_c₀ : c₀ > 0)
  (h_lip : ∀ x y, ‖g x - g y‖ ≤ c₀ * ‖x - y‖) :
  Continuous g := by
  apply Continuous.mono
  exact continuous_of_lipschitz h_lip
  simp

end