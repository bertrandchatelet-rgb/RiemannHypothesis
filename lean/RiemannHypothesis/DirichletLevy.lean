/-
# DirichletLevy.lean — Lévy measure `M_λ` of the Dirichlet–Lévy identity

This file constructs the measure `M_λ ≥ 0` that appears in the Dirichlet–Lévy
identity (Lemme 1 of `connes/pistes.md`):

    Q^geo(G) = ½ ∫_ℝ ∫_ℝ |G(s) − G(s−t)|² ds dM_λ(t) − C(λ)‖G‖²

    M_λ = N(t)dt + Σ_{2≤n≤λ²} Λ(n) n^{−1/2} (δ_{log n} + δ_{−log n})  ≥ 0
    N(t) = e^{−|t|/2}/(1−e^{−2|t|}) = Σ_{k≥0} e^{−(2k+1/2)|t|}  > 0   (t ≠ 0)
    C(λ) = γ + log(8π) + π/2 + 2 Σ_{2≤n≤λ²} Λ(n) n^{−1/2}

The continuous part has infinite total mass (the density has a `1/(2|t|)`
singularity at `0` and a non-integrable tail), so it is only a **Lévy measure**
(`∫ min(1, t²) dM_λ < ∞`), not a finite measure. This file establishes the
foundational, exact, algebraic facts: the density is positive off `0`, equals its
geometric-series form, the atom weights are nonnegative, and the measure is
therefore nonnegative.

References:
- `connes/pistes.md` §1 (Lemme 1), §0.
- `connes/proof.md` §11.2 (identity (F)).
- Connes, arXiv:2602.04022, §4.1 (formulas (9)–(10)).
-/

import Mathlib
import RiemannHypothesis.Axioms

open Real
open Set
open scoped ENNReal
open MeasureTheory

namespace DirichletLevy

/-! ### Positivity of the density -/

/-- `N(t) ≥ 0` for every `t`. -/
theorem levyDensity_nonneg (t : ℝ) : 0 ≤ levyDensity t := by
  by_cases ht : t = 0
  · simp [levyDensity, ht]
  · have hnum : 0 ≤ Real.exp (-|t| / 2) := le_of_lt (Real.exp_pos _)
    have hden : 0 < 1 - Real.exp (-2 * |t|) := by
      have hlt : Real.exp (-2 * |t|) < 1 := by
        rw [← Real.exp_zero]
        exact (Real.exp_strictMono.lt_iff_lt).mpr (by linarith [abs_pos.mpr ht])
      linarith
    simpa [levyDensity, ht] using div_nonneg hnum hden.le

/-- `N(t) > 0` off the origin. -/
theorem levyDensity_pos_of_ne_zero {t : ℝ} (ht : t ≠ 0) : 0 < levyDensity t := by
  have hnum : 0 < Real.exp (-|t| / 2) := Real.exp_pos _
  have hden : 0 < 1 - Real.exp (-2 * |t|) := by
    have hlt : Real.exp (-2 * |t|) < 1 := by
      rw [← Real.exp_zero]
      exact (Real.exp_strictMono.lt_iff_lt).mpr (by linarith [abs_pos.mpr ht])
    linarith
  simpa [levyDensity, ht] using div_pos hnum hden

/-- The geometric-series form of the density, off the origin:
`N(t) = Σ_{k≥0} e^{-|t|/2} · (e^{-2|t|})^k`. -/
theorem levyDensity_eq_tsum {t : ℝ} (ht : t ≠ 0) :
    levyDensity t = ∑' k : ℕ, Real.exp (-|t| / 2) * (Real.exp (-2 * |t|)) ^ k := by
  have hpos : 0 < Real.exp (-2 * |t|) := Real.exp_pos _
  have hr : |Real.exp (-2 * |t|)| < 1 := by
    rw [abs_of_pos hpos]
    rw [← Real.exp_zero]
    exact (Real.exp_strictMono.lt_iff_lt).mpr (by linarith [abs_pos.mpr ht])
  have hgeom : (∑' k : ℕ, (Real.exp (-2 * |t|)) ^ k) = (1 - Real.exp (-2 * |t|))⁻¹ :=
    tsum_geometric_of_abs_lt_one hr
  calc
    levyDensity t = Real.exp (-|t| / 2) / (1 - Real.exp (-2 * |t|)) := by
      simp [levyDensity, ht]
    _ = Real.exp (-|t| / 2) * (1 - Real.exp (-2 * |t|))⁻¹ := by rw [div_eq_mul_inv]
    _ = Real.exp (-|t| / 2) * (∑' k : ℕ, (Real.exp (-2 * |t|)) ^ k) := by rw [hgeom]
    _ = ∑' k : ℕ, Real.exp (-|t| / 2) * (Real.exp (-2 * |t|)) ^ k := by
      exact (tsum_mul_left (a := Real.exp (-|t| / 2))
        (f := fun k : ℕ ↦ (Real.exp (-2 * |t|)) ^ k)).symm


/-- The autocorrelation of a real function: `A_G(t) = ∫_s G(s) G(s−t) ds`. -/
noncomputable def autocorr (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s : ℝ, G s * G (s - t)

/-- Translation invariance of the `L²` mass: `∫ (G(s−t))² ds = ∫ (G s)² ds`. -/
theorem integral_sq_comp_sub_right_eq_self {G : ℝ → ℝ} {t : ℝ} :
    ∫ s : ℝ, (G (s - t)) ^ 2 = ∫ s : ℝ, (G s) ^ 2 := by
  simpa [sub_eq_add_neg] using
    (MeasureTheory.integral_add_right_eq_self (fun u : ℝ => (G u) ^ 2) (-t))

/-- The **continuous part** of the Dirichlet–Lévy identity (the algebraic passage):
`∫_s (G(s) − G(s−t))² ds = 2‖G‖² − 2·A_G(t)`, equivalently
`½∫_s (G(s) − G(s−t))² ds = ‖G‖² − A_G(t)`. -/
theorem continuousDirichletLevy_identity {G : ℝ → ℝ} {t : ℝ}
    (hGsq : Integrable (fun s : ℝ => (G s) ^ 2))
    (hGauto : Integrable (fun s : ℝ => G s * G (s - t))) :
    ∫ s : ℝ, (G s - G (s - t)) ^ 2
      = 2 * (∫ s : ℝ, (G s) ^ 2) - 2 * autocorr G t := by
  have hGtsq : Integrable (fun s : ℝ => (G (s - t)) ^ 2) := hGsq.comp_sub_right t
  have hsum : Integrable (fun s : ℝ => (G s)^2 + (G (s - t))^2) := hGsq.add hGtsq
  have htwice : Integrable (fun s : ℝ => (G s * G (s - t)) * 2) := hGauto.mul_const 2
  have htrans := integral_sq_comp_sub_right_eq_self (G := G) (t := t)
  calc
    ∫ s : ℝ, (G s - G (s - t)) ^ 2
        = ∫ s : ℝ, (G s)^2 + (G (s - t))^2 - (G s * G (s - t)) * 2 := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with s
            ring
    _   = (∫ s : ℝ, (G s)^2 + (G (s - t))^2) - (∫ s : ℝ, (G s * G (s - t)) * 2) := by
            exact MeasureTheory.integral_sub hsum htwice
    _   = ((∫ s : ℝ, (G s)^2) + (∫ s : ℝ, (G (s - t))^2))
            - (∫ s : ℝ, (G s * G (s - t)) * 2) := by
            rw [MeasureTheory.integral_add hGsq hGtsq]
    _   = 2 * (∫ s : ℝ, (G s)^2) - 2 * autocorr G t := by
            rw [htrans, MeasureTheory.integral_mul_const]
            unfold autocorr
            ring


/-! ### Lévy–Khintchine symbol and the compensated Dirichlet–Lévy identity

The Dirichlet–Lévy identity (Lemme 1) states:

`D_λ(ξ) + C(λ) = ∫_ℝ (1 − cos ξt) dM_λ(t)`

where `D_λ(ξ) = Re ψ(1/4 + iξ/2) − log π − 2 Σ_{2≤n≤λ²} Λ(n)/√n · cos(ξ log n)`
is the Fourier symbol of `A_λ^geo`, and `M_λ` is the Lévy measure.

The identity has three ingredients:
1. **Continuous part**: `∫ (1−cos ξt) N(t) dt = Re ψ(1/4 + iξ/2) − ψ(1/4)`.
   This is proved by expanding `N(t)` as a geometric series and evaluating
   `∫_0^∞ (1−cos ξt) e^{−at} dt = ξ²/(a(a²+ξ²))`, then identifying the resulting
   series with the digamma series.
2. **Atomic part**: each atom at `±log n` contributes `2 Λ(n)/√n · (1−cos(ξ log n))`.
3. **Compensation**: the constant `C(λ)` is chosen so that
   `−log π + C(λ) = −ψ(1/4) + 2 Σ Λ/√n`, using `ψ(1/4) = −γ − 3 log 2 − π/2`.

The continuous integral and the digamma value at `1/4` are deep analytic facts;
we state them as axioms (their proof requires the digamma series representation
and the Laplace transform, not yet in mathlib). The atomic integrals and the
algebraic assembly are fully proved. -/

section LevyKhintchineSymbol

/-! #### Axioms for deep analytic identities (pending mathlib formalization) -/

/-! #### The Fourier symbol `D_λ(ξ)` -/

/-! #### Integrability of `1−cos(ξt)` against Dirac measures -/

theorem integrable_one_minus_cos_dirac (a : ℝ) (ξ : ℝ) :
    Integrable (fun t : ℝ => (1 - Real.cos (ξ * t))) (Measure.dirac a) := by
  apply integrable_dirac
  -- Need to show ‖(1 - cos(ξ*a))‖ₑ < ⊤ in ENNReal
  have hcos : -1 ≤ Real.cos (ξ * a) ∧ Real.cos (ξ * a) ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hreal : |(1 - Real.cos (ξ * a))| ≤ (2 : ℝ) := by
    have hle : 1 - Real.cos (ξ * a) ≤ 2 := by linarith
    have hge : -(1 - Real.cos (ξ * a)) ≤ 2 := by linarith
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  -- Convert to ENNReal: |x|ₑ = ENNReal.ofReal |x|
  -- and ENNReal.ofReal (|x|) < ⊤ always
  simpa using ENNReal.ofReal_lt_top (r := |1 - Real.cos (ξ * a)|)


/-! #### Atomic integral: `∫ (1−cos ξt) d(levyAtom n)` -/

/-- The integral of `(1 − cos ξt)` against a single atom
`Λ(n)/√n · (δ_{log n} + δ_{−log n})`. -/
theorem integral_one_minus_cos_levyAtom (n : ℕ) (ξ : ℝ) :
    ∫ t : ℝ, (1 - Real.cos (ξ * t)) ∂ levyAtom n
    = 2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (1 - Real.cos (ξ * Real.log (n : ℝ))) := by
  have hint_pos := integrable_one_minus_cos_dirac (Real.log (n : ℝ)) ξ
  have hint_neg := integrable_one_minus_cos_dirac (-Real.log (n : ℝ)) ξ
  have hsum_int : Integrable (fun t : ℝ => (1 - Real.cos (ξ * t)))
      (Measure.dirac (Real.log (n : ℝ)) + Measure.dirac (-Real.log (n : ℝ))) :=
    hint_pos.add_measure hint_neg
  calc
    ∫ t : ℝ, (1 - Real.cos (ξ * t)) ∂ levyAtom n
        = ∫ t : ℝ, (1 - Real.cos (ξ * t))
            ∂ ((ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ))) •
               (Measure.dirac (Real.log (n : ℝ)) + Measure.dirac (-Real.log (n : ℝ)))) := rfl
    _   = (ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ))).toReal •
            ∫ t : ℝ, (1 - Real.cos (ξ * t))
              ∂ (Measure.dirac (Real.log (n : ℝ)) + Measure.dirac (-Real.log (n : ℝ))) := by
            rw [integral_smul_measure]
    _   = (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) •
            ∫ t : ℝ, (1 - Real.cos (ξ * t))
              ∂ (Measure.dirac (Real.log (n : ℝ)) + Measure.dirac (-Real.log (n : ℝ))) := by
            have hcoeff_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) :=
              div_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (Real.sqrt_nonneg _)
            simp [ENNReal.toReal_ofReal hcoeff_nonneg]
    _   = (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
            ∫ t : ℝ, (1 - Real.cos (ξ * t))
              ∂ (Measure.dirac (Real.log (n : ℝ)) + Measure.dirac (-Real.log (n : ℝ))) := by
            simp [smul_eq_mul]
    _   = (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
            (∫ t : ℝ, (1 - Real.cos (ξ * t)) ∂ (Measure.dirac (Real.log (n : ℝ)))
            + ∫ t : ℝ, (1 - Real.cos (ξ * t)) ∂ (Measure.dirac (-Real.log (n : ℝ)))) := by
            rw [integral_add_measure hint_pos hint_neg]
    _   = (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
            ((1 - Real.cos (ξ * Real.log (n : ℝ))) + (1 - Real.cos (ξ * (-Real.log (n : ℝ))))) := by
            simp_rw [integral_dirac]
    _   = (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
            (2 * (1 - Real.cos (ξ * Real.log (n : ℝ)))) := by
            have hcos_symm : Real.cos (ξ * (-Real.log (n : ℝ))) = Real.cos (ξ * Real.log (n : ℝ)) := by
              calc
                Real.cos (ξ * (-Real.log (n : ℝ))) = Real.cos (-(ξ * Real.log (n : ℝ))) := by ring
                _ = Real.cos (ξ * Real.log (n : ℝ)) := by rw [Real.cos_neg]
            rw [hcos_symm]
            ring
    _   = 2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (1 - Real.cos (ξ * Real.log (n : ℝ))) := by ring

/-! #### Sum of atomic integrals -/

/-- The atomic part of the Lévy integral: the sum over `2 ≤ n ≤ λ²` of the atom integrals. -/
theorem integral_one_minus_cos_levyAtomic (lam : ℝ) (hlam : 1 < lam) (ξ : ℝ) :
    ∫ t : ℝ, (1 - Real.cos (ξ * t)) ∂ levyAtomicMeasure lam hlam
    = 2 * (Finset.Icc 2 (Nat.floor (lam ^ 2))).sum
        (fun n => ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * (1 - Real.cos (ξ * Real.log (n : ℝ)))) := by
  rw [levyAtomicMeasure, integral_finsetSum_measure]
  · simp_rw [integral_one_minus_cos_levyAtom]
    rw [Finset.mul_sum]
    congr 1
    funext n
    ring
  · intro n hn
    have hint_pos := integrable_one_minus_cos_dirac (Real.log (n : ℝ)) ξ
    have hint_neg := integrable_one_minus_cos_dirac (-Real.log (n : ℝ)) ξ
    have hsum : Integrable (fun t : ℝ => (1 - Real.cos (ξ * t)))
        (Measure.dirac (Real.log (n : ℝ)) + Measure.dirac (-Real.log (n : ℝ))) :=
      hint_pos.add_measure hint_neg
    exact hsum.smul_measure ENNReal.ofReal_ne_top

/-! #### The main identity: `D_λ(ξ) + C(λ) = ∫ (1−cos ξt) dM_λ(t)` -/

/-- **The Dirichlet–Lévy identity (Lemme 1)**: the Lévy exponent
`D_λ(ξ) + C(λ)` equals the Lévy–Khintchine integral `∫ (1−cos ξt) dM_λ(t)`.
This is the exact identity that makes `M_λ` the Lévy measure of `A_λ^geo`. -/
theorem dirichletLevy_identity (lam : ℝ) (hlam : 1 < lam) (ξ : ℝ) :
    dirichletLevySymbol lam hlam ξ + levyConstant lam hlam
    = ∫ t : ℝ, (1 - Real.cos (ξ * t)) ∂ levyMeasure lam hlam := by
  rw [levyMeasure]
  -- Split integral of sum using `integral_add_measure`
  have hint_cont := integrable_one_minus_cos_levyContinuous ξ
  have hint_atom : Integrable (fun t : ℝ => (1 - Real.cos (ξ * t))) (levyAtomicMeasure lam hlam) := by
    rw [levyAtomicMeasure, integrable_finsetSum_measure]
    intro n hn
    rw [levyAtom]
    have hpos := integrable_one_minus_cos_dirac (Real.log (n : ℝ)) ξ
    have hneg := integrable_one_minus_cos_dirac (-Real.log (n : ℝ)) ξ
    have hsum : Integrable (fun t : ℝ => (1 - Real.cos (ξ * t)))
        (Measure.dirac (Real.log (n : ℝ)) + Measure.dirac (-Real.log (n : ℝ))) :=
      hpos.add_measure hneg
    exact hsum.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint_cont hint_atom]
  rw [integral_one_minus_cos_levyContinuous ξ, integral_one_minus_cos_levyAtomic lam hlam ξ]
  -- Now we have the algebraic identity:
  -- LHS = (Re ψ(1/4+iξ/2) - log π - 2 Σ (Λ/√n) cos) + (γ + log(8π) + π/2 + 2 Σ Λ/√n)
  -- RHS = (Re ψ(1/4+iξ/2) - ψ(1/4)) + 2 Σ (Λ/√n)(1 - cos)
  -- Using ψ(1/4) = -γ - 3 log 2 - π/2 and log(8π) = log 8 + log π = 3 log 2 + log π.
  rw [dirichletLevySymbol, levyConstant]
  have hdigamma_re : (Complex.digamma (1/4 : ℂ)).re = -Real.eulerMascheroniConstant - 3 * Real.log 2 - Real.pi / 2 := by
    rw [digamma_quarter]
    have hlog2 : (Complex.log (2 : ℂ)).re = Real.log 2 := by
      simpa using Complex.log_ofReal_re (x := (2 : ℝ))
    simp [Complex.ofReal_re, hlog2]
  rw [hdigamma_re]
  have hlog : Real.log (8 * Real.pi) = 3 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) Real.pi_pos.ne.symm]
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      calc
        Real.log (8 : ℝ) = Real.log ((2 : ℝ) ^ 3) := by norm_num
        _ = 3 * Real.log 2 := by rw [Real.log_pow, Nat.cast_ofNat]
    rw [hlog8]
  rw [hlog]
  -- Expand the RHS sum: Σ a*(1-b) = Σ a - Σ a*b
  have hsum_expand : (∑ n ∈ Finset.Icc 2 (Nat.floor (lam ^ 2)),
      (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (1 - Real.cos (ξ * Real.log (n : ℝ))))
      = (∑ n ∈ Finset.Icc 2 (Nat.floor (lam ^ 2)), ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ))
        - (∑ n ∈ Finset.Icc 2 (Nat.floor (lam ^ 2)),
          (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * Real.cos (ξ * Real.log (n : ℝ))) := by
    simp [Finset.sum_sub_distrib, mul_sub]
  rw [hsum_expand]
  -- Now the goal is purely algebraic: Re ψ - 2*S_cos + γ + 3*log 2 + π/2 + 2*S_one
  --                            = Re ψ + γ + 3*log 2 + π/2 + 2*(S_one - S_cos)
  ring

end LevyKhintchineSymbol

end DirichletLevy
