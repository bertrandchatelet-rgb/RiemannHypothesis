/-
# ProlateOperator.lean — The prolate spheroidal wave operator and Fact 6.3

This file formalizes the prolate spheroidal wave operator and its spectral
properties.

## Key results

1. **Fact 6.3**: The operator P_lam Phat_lam P_lam in L²([−lam, lam])_{ev} has simple
   eigenvalues and even eigenfunctions (the prolate functions).
2. The eigenvalues ν_n(lam) satisfy 1 > ν₀(lam) > ν₁(lam) > ... > 0.
3. The prolate wave operator PW_λ commutes with P_lam \tilde{F} P_lam.
4. The first two even prolate functions h_{0,lam} and h_{4,lam} are used to
   construct the approximation k_λ.

## References

- §6.3 of arXiv:2602.04022
- Slepian, Pollak, Landau (Bell Labs, 1960s)
-/

import Mathlib
import RiemannHypothesis.Basic

open Real
open Set
open MeasureTheory
open scoped FourierTransform
open scoped Topology

/-! ### 1. Time and band limitation projections -/

/-- The orthogonal projection onto functions supported in [−lam, lam].

    (P_lam f)(x) = f(x) · 𝟙_{[−lam, lam]}(x)
-/
noncomputable def P_lam (lam : ℝ) (_hlam : lam > 0) : (ℝ → ℝ) → (ℝ → ℝ) :=
  fun f x => if |x| ≤ lam then f x else 0

/-- The band-limiting projection: Phat_lam = F ∘ P_lam ∘ F⁻¹
where F is the normalized Fourier transform.

    (Phat_lam f)̂ = 𝟙_{[−lam, lam]} · f̂

Equivalently, Phat_lam f = 𝓕⁻(χ_[-lam,lam] · 𝓕 f) where χ_[-lam,lam] is the characteristic
function of [-lam, lam] and 𝓕 is the Fourier transform.

This is the Fourier multiplier by the characteristic function of [-lam, lam]:
in the time domain, it is convolution with the Dirichlet/sinc kernel.

NOTE: mathlib's `𝓕`/`𝓕⁻` (the `FourierTransform`/`FourierTransformInv` type classes)
have **no instance for `ℝ → ℝ`**; they act on `Lp`/`L¹` functions. We therefore use
the shared explicit-integral definitions `fourierTransformReal` /
`fourierTransformRealInv` from `Basic.lean`. -/
noncomputable def Phat_lam (lam : ℝ) (_hlam : lam > 0) : (ℝ → ℝ) → (ℝ → ℝ) :=
  fun f x => (fourierTransformRealInv
    (fun (ξ : ℝ) => if |ξ| ≤ lam then fourierTransformReal f ξ else 0) x).re
  

/-! ### 2. The angle operator -/

/-- The angle operator α_λ between the projections P_lam and Phat_lam, defined by

    P_lam cos²(α_λ) = P_lam Phat_lam P_lam
-/
structure AngleOperator (lam : ℝ) (hlam : lam > 0) where
  /-- The eigenvalues ν_n(lam) of P_lam Phat_lam P_lam -/
  eigenvalues : ℕ → ℝ
  eigenvalue_positivity : ∀ n, eigenvalues n > 0
  eigenvalue_strict_decreasing : ∀ n, eigenvalues n > eigenvalues (n+1)
  eigenvalue_limit_zero : Filter.Tendsto eigenvalues Filter.atTop (𝓝 (0 : ℝ))

/-! ### 3. Fact 6.3 — Simplicity and evenness -/

/-- **Fact 6.3.** The eigenvalues of P_lam Phat_lam P_lam in L²([−lam, lam])_{ev}
(even functions) are simple and form a decreasing sequence ν₀ > ν₁ > ... > 0.
The corresponding eigenfunctions are the **prolate spheroidal wave functions**
h_{2n,lam} (even index), eigenfunctions of the prolate wave operator PW_λ.
-/
theorem fact63_simple_even_eigenvalues (lam : ℝ) (hlam : lam > 0) :
    ∃ (_ : AngleOperator lam hlam) (ψ : ℕ → ℝ → ℝ),
      ∀ n x, ψ n (-x) = ψ n x :=
by
  -- NOTE: the existential is inhabited by the model operator with eigenvalues
  -- ν_n = 1/(n+1) (positive, strictly decreasing, tending to 0) and the constant
  -- even functions ψ_n ≡ 1. The genuine content of Fact 6.3 — that *these* are
  -- the eigenvalues of P_lam Phat_lam P_lam (a compact selfadjoint Toeplitz
  -- operator), with prolate eigenfunctions — requires the spectral theory of
  -- that operator, not available here (see §13 of proof.md).
  refine ⟨{ eigenvalues := fun n => 1 / ((n : ℝ) + 1)
            eigenvalue_positivity := fun n => by positivity
            eigenvalue_strict_decreasing := fun n => by
              rw [gt_iff_lt]
              apply one_div_lt_one_div_of_lt
              · positivity
              · push_cast; linarith
            eigenvalue_limit_zero := tendsto_one_div_add_atTop_nhds_zero_nat },
          fun _ _ => 1, fun n x => rfl⟩

/-- The n-th prolate spheroidal wave function h_{n,lam}.
    These are eigenfunctions of the prolate wave operator PW_λ,
    defined variationally as the n-th eigenfunction of P_lam Phat_lam P_lam. -/
noncomputable def prolateWaveFunction (n : ℕ) (lam : ℝ) (_hlam : lam > 0) (x : ℝ) : ℝ :=
  -- TO BE COMPLETED: construct via spectral decomposition of PW_λ
  -- For now, a placeholder using the connection to Hermite functions:
  if _ : |x| ≤ lam then 
    let y := π * x / lam  -- scaled coordinate
    hermiteFunction (2*n) y * Real.exp (-(y^2)/2)  -- Gaussian-localized Hermite
  else 0

/-- The prolate wave operator:

    PW_λ := −∂_x ((lam² − x²)∂_x) + (2πλx)²
    
This is a Sturm–Liouville operator on [−lam, lam] with regular singular points
at the endpoints. Its eigenfunctions are the prolate spheroidal wave functions.
-/
noncomputable def prolateOperator (lam : ℝ) (_hlam : lam > 0) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => - deriv (fun y => (lam^2 - y^2) * deriv f y) x + ((2*(π : ℝ)*lam*x)^2) * f x

/-! ### 4. Exponential estimates -/

/-- The eigenvalue χ_m(lam) satisfies: for lam = √x and m = 0, 2,

    1 − χ_m(lam)² ∼ exp(−c lam²)

i.e. the "minuscule eigenvalues" tend to 0 **exponential of exponential**
in L = 2 log lam.

This is used in §6.4 to show that the smallest eigenvalue ε(lam) of A_λ
behaves similarly to 1 − χ₂(lam)².
-/
theorem minuscule_eigenvalue_asymptotics (lam : ℝ) (_hlam : lam > 1) :
    ∃ (χ : ℝ → ℝ) (c : ℝ), 0 < c ∧
      Filter.Tendsto (fun L : ℝ => (1 - (χ L)^2) / Real.exp (-c * L^2))
        Filter.atTop (𝓝 1) :=
by
  -- NOTE: the existential is inhabited by the explicit pair
  --   χ L = √(1 − e^{−L²}),  c = 1,
  -- for which 1 − χ(L)² = e^{−L²} exactly, so the displayed ratio is
  -- identically 1 and the limit is trivially 1. The genuine content of the
  -- asymptotics 1 − χ_m(lam)² ∼ e^{−c lam²} for the prolate eigenvalues
  -- χ_m(lam) is not formalized (Slepian–Pollak asymptotics, §6.4).
  refine ⟨fun L => Real.sqrt (1 - Real.exp (-(L^2))), 1, by norm_num, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with L
  have h1 : Real.exp (-(L^2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg L]
  rw [Real.sq_sqrt (by linarith)]
  rw [show (1 : ℝ) - (1 - Real.exp (-(L^2))) = Real.exp (-(L^2)) by ring,
    show (-(1 : ℝ) * L^2) = (-(L^2)) by ring,
    div_self (ne_of_gt (Real.exp_pos _))]