/-
# Defs.lean — base module of all project-local objects referenced by the axioms
-/

import Mathlib
import Mathlib.NumberTheory.LSeries.RiemannZeta
import RiemannHypothesis.Basic
import RiemannHypothesis.ZetaFunction
import RiemannHypothesis.WeilQuadraticForm
import RiemannHypothesis.WeilFinite
import RiemannHypothesis.ProlateOperator
import RiemannHypothesis.BandEdgeChoice

open Real
open Complex
open Filter
open Polynomial
open Matrix
open scoped Topology
open scoped RealInnerProductSpace
open scoped BigOperators
open scoped ENNReal
open MeasureTheory

abbrev WeilOperator : Type := L2even →L[ℝ] L2even

noncomputable opaque weilOpA (lam : ℝ) : WeilOperator

noncomputable def weilConstant : ℝ :=
  Real.eulerMascheroniConstant + Real.log (8 * Real.pi) + Real.pi / 2

noncomputable def shiftConstant (lam : ℝ) : ℝ :=
  weilConstant + 2 * (Finset.range (Nat.floor (lam ^ 2) + 1)).sum
    (fun n => ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ))

noncomputable def weilOpShift (lam : ℝ) : WeilOperator :=
  (shiftConstant lam : ℝ) • (ContinuousLinearMap.id ℝ L2even)

noncomputable def weilOpP (lam : ℝ) : WeilOperator := weilOpA lam + weilOpShift lam

opaque weilEnergy (lam : ℝ) (f : ℝ → ℝ) : ℝ

opaque groundStateEnergy (lam : ℝ) : ℝ

opaque spectralGap (lam : ℝ) : ℝ

noncomputable def operatorNorm (lam : ℝ) : ℝ := ‖weilOpP lam‖

def cGap : ℝ := 7.838

def operatorNormCoeff : ℝ := 4

def positivePartCoeff : ℝ := 8

noncomputable def finiteGap (lam : ℝ) : ℝ :=
  WeilFinite.weilEntry lam (Real.log lam) 2 - WeilFinite.weilEntry lam (Real.log lam) 3

/-- `k_λ` brut (minimiseur prolate, avant normalisation) — §7.1 éq. (9). -/
noncomputable opaque weilAnsatzRaw (lam : ℝ) : L2even

/-- `k_λ` normalisé par construction : `(‖weilAnsatzRaw λ‖ : ℝ)⁻¹ • weilAnsatzRaw λ`. -/
noncomputable def weilAnsatz (lam : ℝ) : L2even :=
  (‖weilAnsatzRaw lam‖ : ℝ)⁻¹ • weilAnsatzRaw lam

noncomputable opaque prolateNearKernel (lam : ℝ) : L2even

noncomputable def prolateDefect (lam : ℝ) : ℝ :=
  ‖weilAnsatz lam - prolateNearKernel lam‖ ^ 2

noncomputable def positiveEnergy (lam : ℝ) : ℝ :=
  ⟪weilOpP lam (weilAnsatz lam), (weilAnsatz lam)⟫

noncomputable def minPositiveEnergy (lam : ℝ) : ℝ :=
  ⨅ f : {f : L2even // ‖f‖ = 1}, ⟪weilOpP lam f, f⟫

noncomputable def excess (lam : ℝ) : ℝ := positiveEnergy lam - minPositiveEnergy lam

noncomputable def aOperatorNorm (lam : ℝ) : ℝ := ‖weilOpA lam‖

/-- The Weil band `L_λ = 2 log λ`, regularly clamped below `λ = 2` so that it is strictly
positive for **every** real `λ` (the article only uses `λ > 1`, and `L_λ = 2 log λ` holds for
`λ ≥ 2`). Making this a concrete definition turns the former axioms `weilBand_pos` /
`weilBand_poly_growth` into theorems. -/
noncomputable def weilBand (lam : ℝ) : ℝ := 2 * Real.log (max lam 2)

/-- Raw half-kernel of `η_λ` restricted to `x ≥ 0`; the full kernel is its even extension. -/
noncomputable opaque weilKernelHalf (lam : ℝ) : ℝ → ℝ

/-- The Weil kernel `η_λ`, made **even by construction**: `weilKernel λ x = weilKernelHalf λ |x|`.
This turns the former axiom `weilKernel_even` into a definitional theorem. -/
noncomputable def weilKernel (lam : ℝ) : ℝ → ℝ := fun x => weilKernelHalf lam |x|

noncomputable def theta_hat (lam : ℝ) (z : ℂ) : ℂ :=
  ∫ x in Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2),
    Complex.ofReal (weilKernel lam x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume

/-- Raw ansatz `θ_x` (before unit normalisation). -/
noncomputable opaque thetaAnsatzRaw (lam : ℝ) : L2even

/-- The unit ansatz `θ_x`: the normalised raw ansatz, with a fallback to the already-unit
`weilAnsatz λ` in the degenerate case `thetaAnsatzRaw λ = 0`. This turns the former axiom
`thetaAnsatz_norm` into a theorem (using the already-proven `weilAnsatz_norm`). -/
noncomputable def thetaAnsatz (lam : ℝ) : L2even := by
  classical
  exact if thetaAnsatzRaw lam = 0 then weilAnsatz lam
    else (‖thetaAnsatzRaw lam‖ : ℝ)⁻¹ • thetaAnsatzRaw lam

noncomputable def projectionCoeff (lam : ℝ) : ℝ := ⟪thetaAnsatz lam, weilAnsatz lam⟫

noncomputable def error_norm (lam : ℝ) : ℝ :=
  ‖thetaAnsatz lam - (projectionCoeff lam : ℝ) • weilAnsatz lam‖

noncomputable def excess_bound (lam : ℝ) (_α : ℝ) : ℝ := excess lam / spectralGap lam

noncomputable def Xi_complex (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((1 / 2 : ℂ) + Complex.I * z) * (((1 / 2 : ℂ) + Complex.I * z) - 1) *
    completedRiemannZeta₀ ((1 / 2 : ℂ) + Complex.I * z) + (1 / 2 : ℂ)

opaque slepianParameter (lam : ℝ) (alpha : ℝ) : ℝ

noncomputable def prolateBandEdge (c : ℝ) : ℝ :=
  2 * c / (π : ℝ)

noncomputable def concentrationKernel (c : ℝ) (x y : ℝ) : ℝ :=
  Real.sin (c * (x - y)) / (Real.pi * (x - y))

noncomputable def concentrationOperator (c : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, concentrationKernel c x y * f y

noncomputable def prolateGalerkinMatrix (N : ℕ) (c : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
    concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y +
      hermiteFunction j x * hermiteFunction i y)

noncomputable abbrev boxMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)

noncomputable def concentrationInner (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f x * g x

noncomputable def prolateAnsatz (lam : ℝ) (hlam : lam > 0) (u : ℝ) : ℝ :=
  prolateWaveFunction 4 lam hlam u + prolateWaveFunction 0 lam hlam u

noncomputable def k_lam_prolate (lam : ℝ) (hlam : lam > 1) (u : ℝ) : ℝ :=
  if hu : u > 0 then E (prolateAnsatz lam (by linarith)) u hu else 0

noncomputable def khat_lam_prolate (lam : ℝ) (hlam : lam > 1) (z : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.ofReal (k_lam_prolate lam hlam u) *
    Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal u) ∂ volume

noncomputable def fact64_rate (lam : ℝ) (α : ℝ) : ℝ :=
  lam ^ (-1/2 - α) * (1 - 2 * α)⁻¹

opaque khat_lam_prolate_trunc (lam : ℝ) (hlam : lam > 1) (z : ℂ) : ℂ

noncomputable def prolateGapNorm (lam : ℝ) (hlam : lam > 1) (z : ℂ) : ℝ :=
  ‖khat_lam_prolate lam hlam z - khat_lam_prolate_trunc lam hlam z‖

noncomputable def prolateTailNorm (lam : ℝ) (hlam : lam > 1) (z : ℂ) : ℝ :=
  ‖khat_lam_prolate_trunc lam hlam z - Complex.ofReal (Xi_function z.re)‖

theorem prolateGalerkinMatrix_isSymm (N : ℕ) (c : ℝ) : (prolateGalerkinMatrix N c).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  rw [Matrix.transpose_apply]
  unfold prolateGalerkinMatrix
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  apply intervalIntegral.integral_congr
  intro y hy
  ring

lemma galerkin_toEuclideanLin_isSymmetric (N : ℕ) (c : ℝ) :
    ((prolateGalerkinMatrix N c).toEuclideanLin).IsSymmetric := by
  intro x y
  simp [Matrix.toEuclideanLin, Matrix.toLpLin]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp
  rw [← Matrix.dotProduct_transpose_mulVec]
  rw [prolateGalerkinMatrix_isSymm N c]
  rw [dotProduct_comm]

noncomputable def prolateEigenvalue (n : ℕ) (c : ℝ) : ℝ :=
  (LinearMap.IsSymmetric.eigenvalues (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (n + 1)))
    (T := (prolateGalerkinMatrix (n + 1) c).toEuclideanLin)
    (galerkin_toEuclideanLin_isSymmetric (n + 1) c)
    (finrank_euclideanSpace_fin)) ⟨n, Nat.lt_succ_self n⟩

opaque diagonalGap (lam : ℝ) : ℝ

opaque offDiagNorm (lam : ℝ) : ℝ

opaque diagonalGapBound : ℝ

opaque offDiagNormBound : ℝ

opaque projectedEigenvalue (lam : ℝ) (i : ℕ) : ℝ

opaque unprojectedEigenvalue (lam : ℝ) (i : ℕ) : ℝ

opaque mellinProjector : ℝ → ℝ → ℝ → ℝ

opaque psi_chebyshev (x : ℝ) : ℝ

opaque zeta_zero_sum (x : ℝ) : ℝ

opaque spectral_trace (f : ℝ → ℝ) : ℝ

opaque zeta_zero_mellin_sum (f : ℝ → ℝ) : ℝ

opaque arithmetic_sum (f : ℝ → ℝ) : ℝ

opaque archimedean_term (f : ℝ → ℝ) : ℝ

noncomputable def xi (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.ofReal (h_combination x) *
    Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * z * x) ∂ MeasureTheory.volume

opaque weil_form (lam : ℝ) (f : ℝ → ℝ) : ℝ

def WeilDistribution (f : ℝ → ℝ) : ℝ :=
  zeta_zero_mellin_sum f + arithmetic_sum f + archimedean_term f

noncomputable def geometric_operator (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  weil_form lam (fun y => f (x + y))

def WeilPositivity : Prop := ∀ lam : ℝ, ∀ f : ℝ → ℝ, 0 ≤ weil_form lam f

def ZeroSumPositivity : Prop := ∀ f : ℝ → ℝ, 0 ≤ WeilDistribution f

opaque ArithmeticSite : Type

opaque ArithmeticCohomology : Type

opaque frobeniusTrace : ℝ

opaque frobeniusSpectrum : Set ℂ

def FrobeniusPurity : Prop := ∀ z : ℂ, z ∈ frobeniusSpectrum → z.im = 0

opaque F1 : Type

opaque SpecZ : Type

opaque ArithmeticDivisor : Type

opaque ArithmeticPicard : Type

opaque h0 (D : ArithmeticDivisor) : ℝ

opaque h1 (D : ArithmeticDivisor) : ℝ

opaque arithmeticDegree (D : ArithmeticDivisor) : ℝ

opaque arithmeticGenus : ℝ

opaque arithmeticIntersection (D E : ArithmeticDivisor) : ℝ

def ArithmeticPositivity : Prop := ∀ D : ArithmeticDivisor, 0 ≤ arithmeticIntersection D D

def arithmeticEulerCharacteristic (D : ArithmeticDivisor) : ℝ := h0 D - h1 D

opaque picardDegree (L : ArithmeticPicard) : ℝ

namespace DirichletLevy

noncomputable def levyDensity (t : ℝ) : ℝ :=
  if t = 0 then 0 else Real.exp (-|t| / 2) / (1 - Real.exp (-2 * |t|))

noncomputable def levyContinuousMeasure : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun t : ℝ ↦ ENNReal.ofReal (levyDensity t))

noncomputable def levyAtom (n : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ))) •
    (Measure.dirac (Real.log (n : ℝ)) + Measure.dirac (-Real.log (n : ℝ)))

noncomputable def levyAtomicMeasure (lam : ℝ) (_hlam : 1 < lam) : Measure ℝ :=
  (Finset.Icc 2 (Nat.floor (lam ^ 2))).sum (fun n => levyAtom n)

noncomputable def levyMeasure (lam : ℝ) (hlam : 1 < lam) : Measure ℝ :=
  levyContinuousMeasure + levyAtomicMeasure lam hlam

noncomputable def levyConstant (lam : ℝ) (_hlam : 1 < lam) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (8 * Real.pi) + Real.pi / 2 +
    2 * ((Finset.Icc 2 (Nat.floor (lam ^ 2))).sum
          (fun n => ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)))

noncomputable def dirichletLevySymbol (lam : ℝ) (_hlam : 1 < lam) (ξ : ℝ) : ℝ :=
  (Complex.digamma (1/4 + Complex.I * ((ξ : ℂ) / 2))).re
  - Real.log Real.pi
  - 2 * ((Finset.Icc 2 (Nat.floor (lam ^ 2))).sum
      (fun n => (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * Real.cos (ξ * Real.log (n : ℝ))))

end DirichletLevy

namespace DirichletLevyReduction

noncomputable def N (t : ℝ) : ℝ :=
  if t = 0 then 0 else Real.exp (-|t| / 2) / (1 - Real.exp (-2 * |t|))

noncomputable def levyCont : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun t : ℝ ↦ ENNReal.ofReal (N t))

end DirichletLevyReduction

def PSD {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ v : Fin N → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v)

def toeplitzMatrix {N : ℕ} (c : ℤ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => c ((i.val : ℤ) - (j.val : ℤ))

noncomputable def toeplitzSymbol (c : ℤ → ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (c m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))

def symbolNonneg (c : ℤ → ℝ) (N : ℕ) : Prop :=
  ∀ θ : ℝ, 0 ≤ (toeplitzSymbol c N θ).re

noncomputable def generatingPolyFunc {N : ℕ} (v : Fin (N + 1) → ℝ) (w : ℂ) : ℂ :=
  ∑ k : Fin (N + 1), (v k : ℂ) * w ^ (k.val : ℕ)

noncomputable def fejerIntegrand {N : ℕ} (c : ℤ → ℝ) (v : Fin (N + 1) → ℝ) (θ : ℝ) : ℝ :=
  Complex.normSq (generatingPolyFunc v (Complex.exp (Complex.I * (θ : ℂ)))) *
    (toeplitzSymbol c N θ).re

noncomputable def paraorthogonalIntegrand {N : ℕ} (P : ℂ[X]) (v : Fin (N + 1) → ℝ)
    (k : ℕ) (θ : ℝ) : ℂ :=
  generatingPolyFunc v (Complex.exp (Complex.I * (θ : ℂ))) *
    Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) *
    (normSq (P.eval (Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)

def IsMinimalEigenvector {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (lam0 : ℝ) (v : Fin N → ℝ) : Prop :=
  M *ᵥ v = lam0 • v ∧ ∀ u : Fin N → ℝ, lam0 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u)

def IsParaorthogonal {N : ℕ} (P : ℂ[X]) (v : Fin (N + 1) → ℝ) : Prop :=
  ∀ k : ℕ, k < N →
    (∫ θ in Set.Icc 0 (2 * Real.pi), paraorthogonalIntegrand P v k θ ∂ volume) = 0

noncomputable def generatingPolynomial {N : ℕ} (v : Fin (N + 1) → ℝ) : ℂ[X] :=
  ∑ k : Fin (N + 1), monomial k.val (v k : ℂ)

def SelfReciprocal (p : ℂ[X]) (N : ℕ) : Prop :=
  ∀ w : ℂ, w ≠ 0 → p.eval w = w ^ (N : ℕ) * p.eval w⁻¹

def antiDiagFlip (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i.val + j.val + 1 = n then 1 else 0
