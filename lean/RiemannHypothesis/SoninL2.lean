/-
# SoninL2.lean — the Sonin space as a genuine closed subspace of L²(ℝ)

This file is **brick 1** of the formalisation of the Sonin positivity (Theorem 7.1 of
arXiv:2602.04022, equation (26) of `connes/proof_en_article.md`).

## What is formalised here (0 `sorry`, 0 axiom)

1. Multiplication by the indicator of a measurable set as a **bounded linear operator**
   `indicatorLp s hs : L²(ℝ,ℂ) →L[ℂ] L²(ℝ,ℂ)` with `‖indicatorLp s hs f‖ ≤ ‖f‖`.
2. The Fourier transform on `L²(ℝ,ℂ)` as a continuous linear map `fourierCLM`
   (Plancherel: it is a linear isometry equivalence).
3. The **Sonin space**

     S_λ = { f ∈ L²(ℝ) | f = 0 a.e. on [−λ, λ],  𝓕f = 0 a.e. on [−λ, λ] }

   as the kernel of the continuous linear map
   `f ↦ (1_{[−λ,λ]} f, 1_{[−λ,λ]} 𝓕f)`, hence a **closed** subspace, and the
   a.e. characterisation of its elements.
4. The **Sonin projector** `soninProjection λ`, the orthogonal projection onto `S_λ`:
   it is idempotent, self-adjoint, of operator norm `≤ 1`, and nonnegative as a
   quadratic form.
5. The **formal part of Theorem 7.1**: for every bounded operator `T` (in the
   application, `T = ϑ(g)`) and every `f`,

     Re ⟪T (S (T* f)), f⟫ = ‖S (T* f)‖² ≥ 0,

   i.e. the quadratic form of `ϑ(g) S ϑ(g)*` is nonnegative. This is the inequality
   `Tr(ϑ(g) S ϑ(g)*) ≥ 0` in quadratic form; it is a *theorem* once `S` is an
   orthogonal projection, with no analysis required.

## What remains (bricks 2 and 3, not formalised here)

* Brick 2: the scaling representation `ϑ(g)` of `ℝ₊` on `L²(ℝ)` for `g ∈ C_c^∞(ℝ₊)`
  (an integral of the isometries `U_λ f(x) = λ^{-1/2} f(x/λ)`), and the identification
  of the trace `Tr(ϑ(g) S ϑ(g)*)` with `‖S ϑ(g)*‖²` (Hilbert–Schmidt / trace class;
  currently absent from Mathlib).
* Brick 3: the archimedean Weil distribution `W_∞` (Mellin transform and `Γ'/Γ`) and
  Burnol's inequality `W_∞(g * g*) ≥ Tr(ϑ(g) S ϑ(g)*)` for `g` supported in
  `[2^{-1/2}, 2^{1/2}]` with Mellin transform vanishing at `0` and `i/2`. This is the
  deep analytic input and is *not* formalised.

## References

* §7.1–7.2 of arXiv:2602.04022 (Theorem 7.1, equations (25) and (26))
* Burnol, *Sur certains espaces de Sonin* (2001–2003)
-/

import Mathlib

open MeasureTheory
open scoped FourierTransform InnerProductSpace ENNReal

namespace SoninL2

noncomputable section

/-! ### 1. The Hilbert space and indicator multiplication -/

/-- The Hilbert space `L²(ℝ, ℂ)`. -/
abbrev H : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- Multiplication by the indicator of a measurable set, as a bounded linear operator
on `L²(ℝ, ℂ)`. -/
def indicatorLp (s : Set ℝ) (hs : MeasurableSet s) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun f => MemLp.toLp (s.indicator ⇑f) ((Lp.memLp f).indicator hs)
      map_add' := by
        intro f g
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        by_cases hxs : x ∈ s
        · simp only [Set.indicator_of_mem hxs, Pi.add_apply, hx]
        · simp [Set.indicator_of_not_mem hxs]
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c ((Lp.memLp f).indicator hs)]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        by_cases hxs : x ∈ s
        · simp only [Set.indicator_of_mem hxs, Pi.smul_apply, hx]
        · simp [Set.indicator_of_not_mem hxs] }
    1 (by
      intro f
      rw [one_mul]
      show ‖MemLp.toLp (s.indicator ⇑f) ((Lp.memLp f).indicator hs)‖ ≤ ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_indicator_le ⇑f))
