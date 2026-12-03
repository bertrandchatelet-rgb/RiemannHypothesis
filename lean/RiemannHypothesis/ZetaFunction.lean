/-
# ZetaFunction.lean — Riemann's Ξ function, Fact 6.2 and Fact 6.4

This file formalizes:

1. Riemann's Ξ function in terms of Hermite functions (Fact 6.2)
2. The hard-truncation approximation k_λ of θ_x (§6.4)

The former convergence k̂_λ → Ξ (Fact 6.4) of the hard-truncation route is
handled on the proof path by the prolate route in `SlepianPollakLandau.lean`;
the hard-truncation axiom has been removed.

## References

- §6.2 of arXiv:2602.04022 (Hermite functions and Ξ)
- §6.4 (the approximation k_λ)
- §6.5 (Fact 6.4: prolate-route convergence of Fourier transforms)
-/

import Mathlib
import RiemannHypothesis.Basic

open Real
open Complex
open MeasureTheory

/-! ### Fourier transform convention -/

/-- The Fourier transform of a real function, with the convention
    f̂(z) = ∫ f(x) e^{2π i x z} dx. -/
noncomputable def fourierTransform (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.ofReal (f x) *
    Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume

/-! ### 1. Riemann's Ξ function -/

/- Riemann's Ξ function: Ξ(t) = ξ(1/2 + it) where

    ξ(s) = ½ s(s−1) π^{−s/2} ζ(s) Γ(s/2)

    This is an even entire function whose zeros are the nontrivial zeros
    of ζ(s) mapped to the real line via t = −i(s − 1/2).

    Defined via the explicit integral representation:
      Ξ(t) = 4 ∫₁^{∞} (d/dx (x^{3/2} ψ'(x))) x^{−1/4} cos(½ t log x) dx
    where ψ(x) = Σ_{n=1}^{∞} e^{−n²πx}.
-/

/-- The Jacobi theta function ψ(x) = Σ_{n=1}^{∞} e^{−n²πx}.

Mathematically the series converges absolutely for x > 0, but the *definition*
below is total on ℝ (the n = 0 term is discarded explicitly), so the positivity
hypothesis is not needed to define it. It is therefore carried only in the
documentation; supplying an unprovable `x > 0` argument at every use site was
the source of an ill-posed `by positivity` obligation inside `Xi_function`. -/
noncomputable def thetaFunction (x : ℝ) : ℝ :=
  ∑' (n : ℕ), if n = 0 then 0 else Real.exp (-((n : ℝ)^2) * π * x)

/-- Riemann's Ξ function, defined via the theta integral representation.
    Ξ(t) = 4 ∫₁^{∞} (d/dx (x^{3/2} ψ'(x))) x^{−1/4} cos(½ t log x) dx
    where ψ(x) = Σ_{n=1}^{∞} e^{−n²πx}.
-/
noncomputable def Xi_function (t : ℝ) : ℝ :=
  -- Riemann's theta integral (1859).  The `deriv` acts **only** on `x^{3/2} ψ'(x)`,
  -- *not* on the whole product (the earlier coding differentiated the `cos` factor as
  -- well, which collapsed the integral to the constant `−4 ψ'(1)`; see
  -- `XiDiagnostic.lean` for the history of this fix).
  let integrand (x : ℝ) : ℝ :=
    deriv (fun y : ℝ => y^(3/2 : ℝ) * deriv thetaFunction y) x / x^(1/4 : ℝ) *
    Real.cos ((1/2 : ℝ) * t * Real.log x)
  4 * ∫ x in Set.Ioi 1, integrand x

/-! ### 2. Fact 6.2 — Hermite representation of Ξ -/

/-- **Riemann's explicit profile `Φ`.**

    Φ(u) = Σ_{n≥1} (2π² n⁴ e^{9u/2} − 3π n² e^{5u/2}) e^{−π n² e^{2u}}.

This is the even, super-exponentially decaying function of Riemann's
explicit formula (1859); see Titchmarsh §2.4/§10.1 and Edwards §1.8/§9.
The `n = 0` term is set to `0` (it vanishes anyway) to keep the sum total
on `ℕ`, in the same style as `thetaFunction`. -/
noncomputable def riemannPhi (u : ℝ) : ℝ :=
  ∑' (n : ℕ), if n = 0 then 0 else
    (2 * (π : ℝ) ^ 2 * (n : ℝ) ^ 4 * Real.exp ((9 / 2 : ℝ) * u) -
        3 * (π : ℝ) * (n : ℝ) ^ 2 * Real.exp ((5 / 2 : ℝ) * u)) *
      Real.exp (-(π : ℝ) * (n : ℝ) ^ 2 * Real.exp (2 * u))

/-- The explicit `k` adapted to the project's Fourier convention
`f̂(t) = ∫ f(u) e^{2π i u t} du`.

Riemann's formula, obtained from `Xi_function` by `x = e^{2u}`, reads

    Ξ(t) = 4 ∫_0^∞ Φ(v) cos(t v) dv.

Since `Φ` is even, this is also

    Ξ(t) = 2 ∫_ℝ Φ(v) cos(t v) dv.

The change of variable `v = 2π u` gives

    Ξ(t) = ∫_ℝ (4π Φ(2πu)) cos(2π t u) du,

hence the definition `k(u) = 4π Φ(2πu)`. Since `Φ` is even, the imaginary
part of the Fourier transform of `k` vanishes. -/
noncomputable def fact62FourierK (u : ℝ) : ℝ :=
  4 * (π : ℝ) * riemannPhi (2 * (π : ℝ) * u)

/- **Fact 6.2 (explicit form).** `Ξ` is the Fourier transform of the
explicit function `fact62FourierK = 4π Φ(2π·)`.

The statement and its existential corollary are now *proved* in
`RiemannHypothesis/Fact62Fourier.lean` (which imports this file).  See
`Fact62Fourier.fact62_Xi_is_Fourier_of_riemannPhi` and
`Fact62Fourier.fact62_Xi_is_Fourier_of_k`; the latter module also re-exports
them at the root namespace under their historical names. -/

/-! ### 3. The approximation k_λ of θ_x -/

/-- The prolate-based approximation of the minimal eigenvector θ_x:

    k_λ(u) := E(h_λ)(u),   ∀u ∈ [lam⁻¹, lam]

where h_λ is the linear combination of h_{0,lam}, h_{4,lam} (the prolate
localizations of h₀, h₄) with vanishing integral.

    h_λ(u) = π² u² (2πu² − 3) e^{−πu²}   (same as h_combination but supported on [lam⁻¹, lam])
    k_λ(u) = u^{1/2} · Σ_{n·u ∈ [lam⁻¹, lam]} h_λ(nu)
-/
noncomputable def k_lam_approximation (lam : ℝ) (_hlam : lam > 1) (u : ℝ) : ℝ :=
  if _ : u > 0 then
    Real.sqrt u * ∑' (n : ℕ), if n = 0 then 0 else
      if (n : ℝ) * u ≥ lam⁻¹ ∧ (n : ℝ) * u ≤ lam then
        h_combination ((n : ℝ) * u)
      else 0
  else 0

/-- The true minimizer θ_x for lam = √x: the eigenvector associated to the
smallest eigenvalue ε(lam) of A_λ.

By Point (a'), this minimizer exists, is unique up to sign, is even,
and lies in H₊ = L²₊([−log lam, log lam]).
-/
noncomputable def θ_x_minimizer (lam : ℝ) (_hlam : lam > 1) : ℝ → ℝ :=
  -- TO BE COMPLETED: define as the eigenvector for the minimum eigenvalue of A_λ
  -- This is available via spectral theory once A_λ is constructed.
  fun _ => 0

/-- The Fourier transform of the hard-truncation approximation k_λ. -/
noncomputable def khat_lam (lam : ℝ) (hlam : lam > 1) (z : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.ofReal (k_lam_approximation lam hlam u) *
    Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal u) ∂ volume

/-! ### 4. Fact 6.4 — hard-truncation route (removed)

The hard-truncation route used to be packaged as the axiom
`fact64_hard_truncation_rate`, with the wrapper theorem
`fact64_convergence_klam_to_Xi`.  That route is **off the proof path** (only
the prolate route `fact64_convergence_klam_to_Xi_prolate` is used by
`E3Convergence.lean`) and the axiom has been deleted.

The concrete definitions `k_lam_approximation`, `khat_lam` and the Poisson
estimates in `PoissonH.lean` / `PoissonTails.lean` are kept as standalone
developments; they no longer feed any axiomatic statement.
-/

theorem L_Contrainte (μ0 μ1 ε0 ε1 : ℝ) (hμ : μ0 < μ1) (hε : ε0 > 0 ∧ ε1 > ε0) :
  ∃ (c : ℝ) (_hc : c > 0), ∀ (B : ℝ), B = (μ1 - μ0) / (ε1 - ε0) → B ≥ c := by
  -- La constante de Lipschitz du gap est portée par le rapport B = (μ1−μ0)/(ε1−ε0) > 0
  -- (numérateur = gap μ1−μ0 > 0 par hμ ; dénominateur = ε1−ε0 > 0 par hε.2).
  refine ⟨(μ1 - μ0) / (ε1 - ε0), ?_, ?_⟩
  · exact div_pos (sub_pos_of_lt hμ) (sub_pos_of_lt hε.2)
  · intro B hB
    rw [hB]