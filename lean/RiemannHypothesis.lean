/-
# RiemannHypothesis.lean — Prologue and global imports

This is the entry point for the Lean formalization of Alain Connes' 2026
approach to the Riemann Hypothesis (arXiv:2602.04022).

## Logical structure

The proof strategy (see `proof.md` for the full exposition) proceeds as:

### Stage A — The Letter (Section 5 of arXiv:2602.04022)
For a finite set of primes (e.g. all primes ≤ 13), extremize the *restricted
Weil quadratic form* QW_λ on test functions supported in [lam⁻¹, lam] with lam = √x.
The minimal eigenvector θ_x gives approximations to the zeros of ζ(s) via its
Mellin transform. By Theorem 6.1 (Connes–van Suijlekom) these approximated
zeros lie *exactly* on the critical line ℜ(s) = 1/2.

### Stage B — The strategy (Section 6)
1. **Theorem 6.1**: A general spectral criterion ensuring all zeros of the
   Fourier transform lie on the real line.
2. **Fact 6.2**: Riemann's Ξ function is Ξ = Fourier(E(h)) where h is a
   linear combination of the 0-th and 4-th Hermite functions.
3. **Fact 6.3**: The prolate wave operator P_lam Phat_lam P_lam has simple eigenvalues
   with even eigenfunctions.
4. **Fact 6.4**: The Fourier transforms k̂_λ → Ξ uniformly on compact subsets.
5. **Remaining steps (§6.6)**: (a) spectral simplicity + parity of QW_λ;
   (b) error control ‖θ_x − k_λ‖.

### Stage C — Geometric perspective (Section 7)
The semilocal trace formula on the adele class space Y_S, the Sonin space,
and the prolate operator provide conceptual justification.

## File index

- `RiemannHypothesis/Basic.lean` — Foundational definitions (even functions,
  Toeplitz kernels, the summation map E, Hermite functions h₀, h₄)
- `RiemannHypothesis/Theorem61.lean` — Formal statement of the
  Connes–van Suijlekom criterion for real zeros
- `RiemannHypothesis/WeilQuadraticForm.lean` — The Weil quadratic form QW_λ,
  its restricted form, and the operator A_λ
- `RiemannHypothesis/DirichletLevy.lean` — The Lévy measure `M_λ`, the symbol
  `D_λ(ξ)`, and the Dirichlet–Lévy identity `D_λ(ξ) + C(λ) = ∫(1−cos ξt)dM_λ`
- `RiemannHypothesis/DirichletLevyOperator.lean` — The operator `A_λ^geo`,
  self-adjointness/positivity, and Perron–Frobenius ground-state theory
- `RiemannHypothesis/DirichletLevySpectrum.lean` — Deep spectral content:
  compact resolvent via `D_λ(ξ) → ∞`, discrete spectrum, and the strict
  sign-change argument (Perron–Frobenius simplicity)
- `RiemannHypothesis/ProlateOperator.lean` — The prolate spheroidal wave
  operator PW_λ and Fact 6.3
- `RiemannHypothesis/ZetaFunction.lean` — Riemann's Ξ function, the
  summation map E, Hermite representation (Fact 6.2)
- `RiemannHypothesis/Fact62Hermite.lean` — the Hermite part of Annex F
  (F.16, F.17 and the uniqueness in F.5): `h_combination` as a linear
  combination of `h₀` and `h₄`, zero integral, and uniqueness up to scale
- `RiemannHypothesis/Convergence.lean` — Convergence k̂_λ → Ξ (Fact 6.4)
  and the Hurwitz limit argument
- `RiemannHypothesis/SoninSpace.lean` — The Sonin space, the archimedean
  trace formula, and the positivity estimate (Theorem 7.1)
- `RiemannHypothesis/AdeleClassSpace.lean` — Semilocal adele class space Y_S
  and the semilocal trace formula
- `RiemannHypothesis/BlockingPoints.lean` — Summary of open gaps
  corresponding to the "TO BE COMPLETED" sections of `proof.md`

## Status: IN PROGRESS

Each file is a skeleton with the key definitions, theorem statements, and
proof outlines. Placeholders `sorry` mark the parts that remain to be
filled in. See `proof.md` §9 for the complete list of blocking points.
-/

import Mathlib
import RiemannHypothesis.Basic
import RiemannHypothesis.Fact64L2Bridge
import RiemannHypothesis.Theorem61
import RiemannHypothesis.WeilQuadraticForm
import RiemannHypothesis.DirichletLevy
import RiemannHypothesis.DirichletLevyOperator
import RiemannHypothesis.ToeplitzWKB
import RiemannHypothesis.AsymptoticC1
import RiemannHypothesis.DirichletLevySpectrum
import RiemannHypothesis.ProlateOperator
import RiemannHypothesis.ZetaFunction
import RiemannHypothesis.Fact62Fourier
import RiemannHypothesis.Fact62Hermite

import RiemannHypothesis.GaussianEigen
import RiemannHypothesis.PoissonH
import RiemannHypothesis.PoissonTails
import RiemannHypothesis.Convergence
import RiemannHypothesis.SoninSpace
import RiemannHypothesis.AdeleClassSpace
import RiemannHypothesis.SpectralHypotheses
import RiemannHypothesis.SpectralTheory
import RiemannHypothesis.PointD
import RiemannHypothesis.BlockingPoints
import RiemannHypothesis.SlepianPollakLandau
import RiemannHypothesis.E2bErrorControl
import RiemannHypothesis.RayleighRitz
import RiemannHypothesis.WeilFinite
import RiemannHypothesis.DiagonaliteM
import RiemannHypothesis.E1SimplicityParity
import RiemannHypothesis.E2aMeasurement
import RiemannHypothesis.ProlateRate
import RiemannHypothesis.MellinPaleyWiener
import RiemannHypothesis.UniformConvergenceBridge
import RiemannHypothesis.ThetaHatConvergence
import RiemannHypothesis.ThetaHatCompact
import RiemannHypothesis.Parity
import RiemannHypothesis.RHFinal
import RiemannHypothesis.WeylCertification
import RiemannHypothesis.E3Convergence
import RiemannHypothesis.ToeplitzRealZeros
import RiemannHypothesis.Interlacing
import RiemannHypothesis.Rouche
import RiemannHypothesis.Hurwitz
import RiemannHypothesis.TraceFormula
import RiemannHypothesis.LocalTraceFormula
import RiemannHypothesis.FrobeniusF1
import RiemannHypothesis.ArithmeticRiemannRoch
import RiemannHypothesis.Theorem61Refine
import RiemannHypothesis.ToeplitzInterlacing
import RiemannHypothesis.Axioms
import RiemannHypothesis.Verification

