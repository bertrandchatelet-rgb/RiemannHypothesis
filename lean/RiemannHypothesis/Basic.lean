/-
# Basic.lean — Foundational definitions for Connes 2026 approach

This file defines the basic mathematical objects used throughout the
formalization of the Connes 2026 approach to the Riemann Hypothesis.

## Contents

1. Even functions and even Schwartz space
2. Toeplitz-type kernels and their associated quadratic forms
3. The interval [lam⁻¹, lam] and its logarithmic L² space
4. The summation map E (from Hermite functions to k)
5. Basic Hermite functions h₀, h₄
-/

import Mathlib
open scoped ENNReal
open Real
open Complex
open MeasureTheory
open Set

/-! ### 1. Even functions -/

/-- Reindexing lemma: an almost-everywhere statement w.r.t. Lebesgue measure is
invariant under `x ↦ -x`, because `volume` is negation-invariant
(`Measure.map_neg_eq_self`). Used by the `Subspace` structure proofs below and by
`WeilQuadraticForm.H_plus`. -/
lemma ae_neg {P : ℝ → Prop} (h : ∀ᵐ x ∂ (volume : Measure ℝ), P x) :
    ∀ᵐ x ∂ (volume : Measure ℝ), P (-x) := by
  have hm : Filter.map (Neg.neg : ℝ → ℝ) (ae (volume : Measure ℝ)) = ae (volume : Measure ℝ) := by
    rw [show (Neg.neg : ℝ → ℝ) = ⇑(MeasurableEquiv.neg ℝ) from rfl, MeasurableEquiv.map_ae]
    congr 1
    exact Measure.map_neg_eq_self (volume : Measure ℝ)
  rw [← hm] at h
  exact Filter.eventually_map.mp h

/-- Reindexing under `x ↦ -x` for an arbitrary measure `μ` which is negation-invariant
(`μ.map Neg.neg = μ`). This covers, e.g., `volume.restrict (Icc (-L) L)` used by
`WeilQuadraticForm.H_plus`. -/
lemma ae_neg_of_map_eq {μ : Measure ℝ} (hμ : Measure.map Neg.neg μ = μ)
    {P : ℝ → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ, P (-x) := by
  have hμ' : Measure.map (⇑(MeasurableEquiv.neg ℝ)) μ = μ := by
    simpa only [MeasurableEquiv.neg_apply] using hμ
  have hm : Filter.map (Neg.neg : ℝ → ℝ) (ae μ) = ae μ := by
    rw [show (Neg.neg : ℝ → ℝ) = ⇑(MeasurableEquiv.neg ℝ) from rfl,
      MeasurableEquiv.map_ae, hμ']
  rw [← hm] at h
  exact Filter.eventually_map.mp h

/-- The space of even functions in L²(ℝ) — those satisfying f(−x) = f(x) a.e. -/
noncomputable def L2even : Subspace ℝ (Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)) where
  carrier := { f | ∀ᵐ x ∂ (volume : Measure ℝ), (f : ℝ → ℝ) (-x) = (f : ℝ → ℝ) x }
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    filter_upwards with x
    simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    filter_upwards [ae_neg ha, ae_neg hb, Lp.coeFn_add a b, ae_neg (Lp.coeFn_add a b)]
      with x hax hbx hab habx
    -- hax : a x = a(-x) (after `neg_neg`); goal: (a+b)(-x) = (a+b) x
    simp only [neg_neg] at hax hbx
    rw [habx, hab]
    simp only [Pi.add_apply]
    rw [hax, hbx]
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    filter_upwards [ae_neg ha, Lp.coeFn_smul c a, ae_neg (Lp.coeFn_smul c a)]
      with x hax hsa hsax
    simp only [neg_neg] at hax
    rw [hsax, hsa]
    simp only [Pi.smul_apply]
    rw [hax]

/-- The space of even Schwartz functions. -/
def SchwartzEven : Set (ℝ → ℝ) :=
  { f | (∃ F : SchwartzMap ℝ ℝ, ⇑F = f) ∧ ∀ x, f (-x) = f x }

/-! ### 2. Toeplitz-type quadratic forms -/

/-- The **even extension** of a function `D : ℝ → ℝ`:
`evenExtension D x = if x ≥ 0 then D x else D (-x)`. This is a true *definition* (not an
overridable structure field), so `evenExtension D` is even and symmetric by construction. -/
noncomputable def evenExtension (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≥ 0 then D x else D (-x)

/-- The even extension is **even**: `evenExtension D (-t) = evenExtension D t`. -/
lemma evenExtension_even (D : ℝ → ℝ) : ∀ t, evenExtension D (-t) = evenExtension D t := by
  intro t
  unfold evenExtension
  split_ifs with h1 h2
  · have ht0 : t = 0 := by linarith
    subst t
    simp
  · rfl
  · simp [neg_neg]
  · have : -t ≥ 0 := by linarith
    contradiction

/-- The even extension of the zero function is identically zero. -/
lemma evenExtension_zero (x : ℝ) : evenExtension (fun _ : ℝ => 0) x = 0 := by
  unfold evenExtension
  split_ifs <;> rfl

/-- A kernel D: [0,L] → ℝ whose even extension D̃(x−y) defines a quadratic form.
This is the data required by Theorem 6.1. -/
structure ToeplitzKernel (L : ℝ) (hL : L > 0) where
  /-- The distribution on [0,L] -/
  D : ℝ → ℝ
  /-- The support of the even extension lies in [−L, L]. -/
  support_Dtilde : Function.support (evenExtension D) ⊆ Set.Icc (-L) L

/-- The even extension `D̃` of the kernel `K.D` to `[−L, L]` — a true definition (hence even and
symmetric by construction, see `toeplitzKernel_Dtilde_symmetric`). -/
noncomputable def ToeplitzKernel.Dtilde {L : ℝ} {hL : L > 0} (K : ToeplitzKernel L hL) (x : ℝ) : ℝ :=
  evenExtension K.D x

/-- The even extension `D̃` is **even**: `Dtilde (-t) = Dtilde t`. Automatic from the definition
`evenExtension` — this holds for *every* Toeplitz kernel. -/
lemma toeplitzKernel_Dtilde_even {L : ℝ} {hL : L > 0} (K : ToeplitzKernel L hL) :
    ∀ t : ℝ, K.Dtilde (-t) = K.Dtilde t := by
  intro t
  simpa [ToeplitzKernel.Dtilde] using evenExtension_even K.D t

/-- **The `selfadjoint` field of `HypothesisH1` is a tautology**: for any Toeplitz kernel,
`Dtilde (x - y) = Dtilde (y - x)` (since `y - x = -(x - y)` and `Dtilde` is even). So H1 reduces
to the *lower-boundedness* requirement only. -/
lemma toeplitzKernel_Dtilde_symmetric {L : ℝ} {hL : L > 0} (K : ToeplitzKernel L hL) :
    ∀ x y : ℝ, K.Dtilde (x - y) = K.Dtilde (y - x) := by
  intro x y
  have h := evenExtension_even K.D (x - y)
  rw [neg_sub] at h
  simpa [ToeplitzKernel.Dtilde] using h.symm

/-- The quadratic form associated to a Toeplitz kernel on L²([−L/2, L/2]).
Given by ∫∫ f(x) D̃(x−y) f(y) dx dy. -/
noncomputable def toeplitzQuadraticForm {L : ℝ} {hL : L > 0} (K : ToeplitzKernel L hL) :
    (Lp ℝ 2 (volume.restrict (Set.Icc (-L/2) (L/2)))) → ℝ :=
  λ f =>
    ∫ x in Set.Icc (-L/2) (L/2),
      ∫ y in Set.Icc (-L/2) (L/2),
        (f x) * (K.Dtilde (x - y)) * (f y)
      ∂ volume
    ∂ volume

/-! ### 3. The interval [lam⁻¹, lam] with logarithmic measure -/

/-- The fundamental interval [lam⁻¹, lam] ⊂ ℝ⁺ for lam > 1. -/
def lamInterval (lam : ℝ) (_hlam : lam > 1) : Set ℝ :=
  Set.Icc (lam⁻¹) lam

/-- The Hilbert space L²([lam⁻¹, lam], du/u) with the multiplicative Haar measure.

Declared as `abbrev` (rather than `def`) so that the type is **transparent**:
type-class instances such as `Norm`/`InnerProductSpace` on the underlying `Lp`
are then found by unification. As an opaque `def`, `L2_log lam hlam` blocked
instance synthesis (e.g. `Norm (L2_log lam hlam)`) in dependent files. -/
abbrev L2_log (lam : ℝ) (hlam : lam > 1) : Type :=
  Lp ℝ (2 : ℝ≥0∞) ((volume.restrict (lamInterval lam hlam)).withDensity
    (fun u : ℝ ↦ ENNReal.ofReal (1 / u)))

/-! ### 4. The summation map E -/

/-- The summation map E: for f: ℝ⁺ → ℝ, define

    E(f)(u) := u^(1/2) · Σ_{n=1}^{∞} f(nu)

This maps Hermite functions to the function k whose Fourier transform is Ξ.
-/
noncomputable def E (f : ℝ → ℝ) (u : ℝ) (_hu : u > 0) : ℝ :=
  Real.sqrt u * ∑' (n : ℕ), if n = 0 then 0 else f (n * u)

/-- Fourier transform of a real function at a real frequency, with the
convention `f̂(ξ) = ∫ f(x) e^{2π i x ξ} dx`, returned as a complex number.

Placed here (in the base module) so that all dependent files share a single
definition: mathlib's `𝓕` (the `FourierTransform` type class) has **no instance
for `ℝ → ℝ`** — it acts on `Lp`/`L¹` functions — so an explicit integral
convention is required, and duplicating it in two modules collides at the
umbrella `RiemannHypothesis.lean` import. -/
noncomputable def fourierTransformReal (f : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.ofReal (f x) *
    Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I *
      Complex.ofReal ξ * Complex.ofReal x) ∂ volume

/-- Inverse Fourier transform with the conjugate exponential, sending a complex
function of the frequency back to a complex function of time. -/
noncomputable def fourierTransformRealInv (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ξ : ℝ, g ξ *
    Complex.exp (-((2 : ℂ) * Complex.ofReal π * Complex.I *
      Complex.ofReal ξ * Complex.ofReal x)) ∂ volume

/-! ### 5. Hermite functions -/

/-- The n-th Hermite polynomial (physicist's convention).
    H_n(x) = (−1)ⁿ exp(x²) (d/dx)ⁿ exp(−x²)
    
    Defined via the recurrence relation:
      H_0(x) = 1
      H_1(x) = 2x
      H_{n+2}(x) = 2x·H_{n+1}(x) − 2(n+1)·H_n(x)
    
    Equivalently, H_n(x) = 2^(n/2) · He_n(√2 · x) where He_n are the
    probabilists' Hermite polynomials from `Polynomial.hermite`. -/
noncomputable def hermitePolynomial : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n+2, x => 2 * x * hermitePolynomial (n+1) x - 2 * ((n : ℝ) + 1) * hermitePolynomial n x

/-- The n-th Hermite function (normalized eigenfunction of the quantum harmonic oscillator).
    h_n(x) = (π^(−1/4) / √(2ⁿ n!)) · H_n(x) · exp(−x²/2) -/
noncomputable def hermiteFunction (n : ℕ) (x : ℝ) : ℝ :=
  let norm := ((π : ℝ) ^ (-1/4 : ℝ)) / Real.sqrt ((2:ℝ)^(n : ℕ) * (Nat.factorial n : ℝ))
  norm * hermitePolynomial n x * Real.exp (-(x^2) / 2)

/-- The 0-th Hermite function: h₀(x) = π^(−1/4) · exp(−x²/2) -/
noncomputable def hermite0 (x : ℝ) : ℝ :=
  (π : ℝ) ^ (-1/4 : ℝ) * Real.exp (-(x^2) / 2)

/-- The 4-th Hermite function:
    h₄(x) = (π^(−1/4) / √(16·24)) · (16x⁴ − 48x² + 12) · exp(−x²/2) -/
noncomputable def hermite4 (x : ℝ) : ℝ :=
  let normFactor := ((π : ℝ) ^ (-1/4 : ℝ)) / Real.sqrt ((16 : ℝ) * (24 : ℝ))
  normFactor * (16*x^4 - 48*x^2 + 12) * Real.exp (-(x^2) / 2)

/-- The unique (up to scale) linear combination of h₀ and h₄ with vanishing integral.

    h(u) = π² u² (2πu² − 3) e^{−πu²}

This is Fact 6.2's h.
-/
noncomputable def h_combination (u : ℝ) : ℝ :=
  (π : ℝ)^2 * u^2 * (2*(π:ℝ)*u^2 - 3) * Real.exp (-(π:ℝ)*u^2)

/-- The function k = E(h) whose Fourier transform is the Riemann Ξ function.
    k(u) = u^(1/2) · Σ_{n=1}^{∞} h(nu),   u > 0
-/
noncomputable def k_function (u : ℝ) (hu : u > 0) : ℝ :=
  E h_combination u hu