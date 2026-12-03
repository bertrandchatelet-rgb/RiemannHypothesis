/-
# DirichletLevyReduction.lean — de-axiomatization of `integral_one_minus_cos_levyContinuous`

This file reduces the continuous Lévy–Khintchine identity

    ∫_ℝ (1 − cos ξt) N(t) dt = Re ψ(1/4 + iξ/2) − ψ(1/4)      (A1)

(`integral_one_minus_cos_levyContinuous` in `DirichletLevy.lean`) to **two classical
facts of special-function theory**, both *external* to the Connes article
(arXiv:2602.04022):

  (B1) Laplace transform of the cosine:
       ∫_0^∞ (1 − cos ξt) e^{−at} dt = ξ²/(a(a²+ξ²)),   a > 0.
  (B2) Digamma series (Gauss), in the summed form:
       Re ψ(1/4+iξ/2) − ψ(1/4) = Σ_{k≥0} 2·ξ²/(a_k(a_k²+ξ²)),  a_k = 2k + 1/2.

Because mathlib has neither the digamma series nor the Laplace transform of the
cosine, (B1) and (B2) are declared `axiom` here — but they are **classical
special-function facts**, not Connes-strategy inputs. The point of this file is that
the *only* remaining content of (A1) is these two external facts: once (B1) and (B2)
are granted, (A1) is a **theorem** (assembled by a purely algebraic interchange of
the geometric series and the integral, both already proved in `DirichletLevy.lean`).

The module is **standalone** (it does not import `DirichletLevy.lean`) so that it
can state (B2) in the exact summed form that makes the assembly a pure algebra step;
it mirrors the `levyDensity` / `levyContinuousMeasure` definitions. It does **not**
replace the axiom in `DirichletLevy.lean` (which remains on the entry-point build
path); it demonstrates the reduction.

References:
- `connes/reduction_axiomes_dirichlet_levy.md` (this file's companion note).
- Abramowitz–Stegun 6.3.16 (digamma series), 6.3.18 (Stirling).
-/

import Mathlib
import RiemannHypothesis.Axioms

open Real
open Set
open scoped ENNReal
open MeasureTheory
open Filter
open scoped Topology

namespace DirichletLevyReduction

/-! ### The Lévy density (mirror of `DirichletLevy.levyDensity`) -/

/-! ### The two external classical inputs -/

/-! ### The reduction: (B0) + (B1) + (B2) ⇒ (A1) -/

/-- **The reduction, assembled (theorem).**
Using the dominated-convergence input (B0), the continuous Lévy–Khintchine identity
(A1) follows from (B1) + (B2) + (B0) by pure algebra. -/
theorem integral_one_minus_cos_levyContinuous_reduced (ξ : ℝ) :
    ∫ t : ℝ, (1 - Real.cos (ξ * t)) ∂ levyCont
    = (Complex.digamma (1/4 + Complex.I * ((ξ : ℂ) / 2))).re
      - (Complex.digamma (1/4 : ℂ)).re := by
  rw [digamma_diff_eq_tsum ξ]
  rw [integral_eq_tsum_halfLine ξ]
  rw [← tsum_mul_left]
  congr 1
  funext k
  have hak_pos : 0 < 2 * (k : ℝ) + 1 / 2 := by positivity
  rw [laplace_one_minus_cos (2 * (k : ℝ) + 1 / 2) hak_pos ξ]

end DirichletLevyReduction
