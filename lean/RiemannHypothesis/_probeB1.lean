import Mathlib

open scoped BigOperators Real ComplexConjugate
open Complex MeasureTheory

noncomputable section

example (x : ℝ) (a b : ℝ) :
    (((x ^ a : ℝ) : ℂ) * (((Real.cos (b * Real.log x) : ℂ) +
        (Real.sin (b * Real.log x) : ℂ) * Complex.I))).re =
      x ^ a * Real.cos (b * Real.log x) := by
  rw [Complex.mul_re]
  simp [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  ring

example (θ : ℝ) : ((Real.sin θ : ℂ) * Complex.I).re = 0 := by
  rw [Complex.mul_I_re]
  simp [Complex.ofReal_im]

example (θ : ℝ) : ((Real.sin θ : ℂ) * Complex.I).im = Real.sin θ := by
  rw [Complex.mul_I_im]
  simp [Complex.ofReal_re]
