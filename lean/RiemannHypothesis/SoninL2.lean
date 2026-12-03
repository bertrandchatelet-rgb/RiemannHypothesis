/-
# SoninL2.lean — the Sonin space, the Sonin projector, and Theorem 7.1

This file is the machine-checked core of the Sonin positivity (Theorem 7.1 of
arXiv:2602.04022, equation (26) of `connes/proof_en_article.md`).

## What is formalised here (0 `sorry`, 0 axiom)

1. Multiplication by the indicator of a measurable set as a **bounded linear operator**
   `indicatorLp s hs : H →L[ℂ] H`: contraction, operator norm `≤ 1`, idempotence, and
   the vanishing criterion `1_s f = 0 ↔ f = 0` a.e. on `s`.
2. The Fourier transform on `H = L²(ℝ,ℂ)` as a continuous linear map `fourierCLM`
   (Plancherel: it preserves the norm and the inner product, is bijective, and is
   invertible as a bounded operator).
3. The **Sonin space**

     S_λ = { f ∈ L²(ℝ) | f = 0 a.e. on [−λ, λ],  𝓕f = 0 a.e. on [−λ, λ] }

   as the kernel of the continuous linear map `f ↦ (1_{[−λ,λ]} f, 1_{[−λ,λ]} 𝓕f)`,
   hence a **closed** subspace, together with the a.e. characterisation of its elements.
4. The **Sonin projector** `soninProjection λ`, the orthogonal projection onto `S_λ`:
   it is idempotent, self-adjoint, of operator norm `≤ 1`, has range `S_λ` and kernel
   `S_λ^⊥`, is a positive operator, and satisfies `⟪S f, f⟫ = ‖S f‖²`.
5. The **formal part of Theorem 7.1**: for every bounded operator `T` (in the
   application, `T = ϑ(g)`) and every `f`,

     ⟪T (S (T* f)), f⟫ = ‖S (T* f)‖² ≥ 0,

   i.e. the quadratic form of `ϑ(g) S ϑ(g)*` is nonnegative (indeed
   `T S T*` is a positive operator).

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
open scoped FourierTransform InnerProductSpace ComplexInnerProductSpace ENNReal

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
        have hf : MemLp (s.indicator ⇑f) 2 (volume : Measure ℝ) := (Lp.memLp f).indicator hs
        have hg : MemLp (s.indicator ⇑g) 2 (volume : Measure ℝ) := (Lp.memLp g).indicator hs
        have hfg : MemLp (s.indicator ⇑(f + g)) 2 (volume : Measure ℝ) :=
          (Lp.memLp (f + g)).indicator hs
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp hfg,
          Lp.coeFn_add (MemLp.toLp (s.indicator ⇑f) ((Lp.memLp f).indicator hs))
            (MemLp.toLp (s.indicator ⇑g) ((Lp.memLp g).indicator hs)),
          MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        by_cases hxs : x ∈ s
        · simp only [Set.indicator_of_mem hxs, h1, h2, h3, h4, h5, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hxs, h1, h2, h3, h4, Pi.add_apply,
            zero_add]
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply]
        have hf : MemLp (s.indicator ⇑f) 2 (volume : Measure ℝ) := (Lp.memLp f).indicator hs
        have hcf : MemLp (s.indicator ⇑(c • f)) 2 (volume : Measure ℝ) :=
          (Lp.memLp (c • f)).indicator hs
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp hcf,
          Lp.coeFn_smul c (MemLp.toLp (s.indicator ⇑f) ((Lp.memLp f).indicator hs)),
          MemLp.coeFn_toLp hf,
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        by_cases hxs : x ∈ s
        · simp only [Set.indicator_of_mem hxs, h1, h2, h3, h4, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hxs, h1, h2, h3] }
    1 (by
      intro f
      rw [one_mul]
      show ‖MemLp.toLp (s.indicator ⇑f) ((Lp.memLp f).indicator hs)‖ ≤ ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_indicator_le ⇑f))

/-- Unfolding lemma for `indicatorLp`. -/
theorem indicatorLp_apply (s : Set ℝ) (hs : MeasurableSet s) (f : H) :
    indicatorLp s hs f = MemLp.toLp (s.indicator ⇑f) ((Lp.memLp f).indicator hs) := rfl

/-- Truncation is a contraction on `L²`. -/
theorem norm_indicatorLp_apply_le (s : Set ℝ) (hs : MeasurableSet s) (f : H) :
    ‖indicatorLp s hs f‖ ≤ ‖f‖ := by
  rw [indicatorLp_apply, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_indicator_le ⇑f)

/-- Truncation has operator norm `≤ 1`. -/
theorem opNorm_indicatorLp_le (s : Set ℝ) (hs : MeasurableSet s) :
    ‖indicatorLp s hs‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun f => by
    rw [one_mul]; exact norm_indicatorLp_apply_le s hs f

/-- Truncation is idempotent. -/
theorem indicatorLp_idem (s : Set ℝ) (hs : MeasurableSet s) (f : H) :
    indicatorLp s hs (indicatorLp s hs f) = indicatorLp s hs f := by
  have h2 : MemLp (s.indicator ⇑f) 2 (volume : Measure ℝ) := (Lp.memLp f).indicator hs
  have h4 : (indicatorLp s hs f : ℝ → ℂ) =ᵐ[volume] s.indicator ⇑f :=
    MemLp.coeFn_toLp h2
  have h1 : MemLp (s.indicator ⇑(indicatorLp s hs f)) 2 (volume : Measure ℝ) :=
    (Lp.memLp (indicatorLp s hs f)).indicator hs
  have h3 : (s.indicator ⇑(indicatorLp s hs f) : ℝ → ℂ) =ᵐ[volume] s.indicator ⇑f := by
    filter_upwards [h4] with x hx
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs, hx]
    · simp only [Set.indicator_of_notMem hxs]
  rw [indicatorLp_apply, indicatorLp_apply]
  exact MemLp.toLp_congr h1 h2 h3

/-- `1_s f = 0` in `L²` iff `f` vanishes a.e. on `s`. -/
theorem indicatorLp_eq_zero_iff (s : Set ℝ) (hs : MeasurableSet s) (f : H) :
    indicatorLp s hs f = 0 ↔ ∀ᵐ x ∂(volume : Measure ℝ), x ∈ s → (f : ℝ → ℂ) x = 0 := by
  rw [indicatorLp_apply,
    ← MemLp.toLp_zero (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (volume : Measure ℝ)),
    MemLp.toLp_eq_toLp_iff]
  constructor
  · intro h
    filter_upwards [h] with x hx hxs
    simpa [Set.indicator_of_mem hxs] using hx
  · intro h
    filter_upwards [h] with x hx
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]; exact hx hxs
    · rw [Set.indicator_of_notMem hxs]; rfl

/-! ### 2. The Fourier transform on `L²(ℝ,ℂ)` (Plancherel) -/

/-- **Plancherel.** The Fourier transform on `L²(ℝ,ℂ)` as a linear isometry equivalence. -/
def fourierLE : H ≃L[ℂ] H :=
  (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv

/-- The Fourier transform on `L²(ℝ,ℂ)` as a continuous linear map. -/
def fourierCLM : H →L[ℂ] H := (fourierLE : H →L[ℂ] H)

theorem fourierCLM_apply (f : H) : fourierCLM f = 𝓕 f := rfl

/-- Plancherel: the Fourier transform preserves the `L²` norm. -/
@[simp] theorem norm_fourierCLM (f : H) : ‖fourierCLM f‖ = ‖f‖ :=
  (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f

/-- Plancherel: the Fourier transform preserves the inner product. -/
theorem inner_fourierCLM (f g : H) : ⟪fourierCLM f, fourierCLM g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map f g

theorem injective_fourierCLM : Function.Injective fourierCLM :=
  fun _ _ h => fourierLE.injective h

theorem surjective_fourierCLM : Function.Surjective fourierCLM :=
  fun g => ⟨fourierLE.symm g, fourierLE.apply_symm_apply g⟩

/-- `𝓕` is a *linear isometry equivalence*, so it is invertible as a bounded operator. -/
theorem fourierCLM_comp_inverse :
    fourierCLM ∘L (fourierLE.symm : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp [fourierCLM]

/-! ### 3. The Sonin space `S_λ` -/

/-- The continuous linear map `f ↦ (1_{[-λ,λ]} f, 1_{[-λ,λ]} 𝓕f)`. -/
def soninMap (lam : ℝ) : H →L[ℂ] H × H :=
  (indicatorLp (Set.Icc (-lam) lam) measurableSet_Icc).prod
    ((indicatorLp (Set.Icc (-lam) lam) measurableSet_Icc).comp fourierCLM)

/-- **The Sonin space**
`S_λ = { f ∈ L²(ℝ,ℂ) | f = 0 a.e. on [-λ,λ] and 𝓕f = 0 a.e. on [-λ,λ] }`,
realised as the kernel of the continuous linear map `soninMap lam`. -/
def soninSpace (lam : ℝ) : ClosedSubmodule ℂ H :=
  ⟨LinearMap.ker (soninMap lam).toLinearMap, (soninMap lam).isClosed_ker⟩

theorem mem_soninSpace_iff {lam : ℝ} {f : H} :
    f ∈ soninSpace lam ↔
      indicatorLp (Set.Icc (-lam) lam) measurableSet_Icc f = 0 ∧
        indicatorLp (Set.Icc (-lam) lam) measurableSet_Icc (fourierCLM f) = 0 := by
  simp [soninSpace, soninMap, LinearMap.mem_ker]

/-- The a.e. characterisation of the elements of `S_λ`: `f` and `𝓕f` vanish a.e. on `[-λ,λ]`. -/
theorem mem_soninSpace_iff_ae {lam : ℝ} {f : H} :
    f ∈ soninSpace lam ↔
      (∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc (-lam) lam → (f : ℝ → ℂ) x = 0) ∧
        (∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc (-lam) lam →
          (fourierCLM f : ℝ → ℂ) x = 0) := by
  rw [mem_soninSpace_iff, indicatorLp_eq_zero_iff, indicatorLp_eq_zero_iff]

theorem soninSpace_isClosed (lam : ℝ) : IsClosed (soninSpace lam : Set H) :=
  (soninSpace lam).isClosed

/-! ### 4. The Sonin projector -/

section OrthogonalProjection

variable (K : Submodule ℂ H) [K.HasOrthogonalProjection]

theorem starProjection_idem : IsIdempotentElem K.starProjection :=
  Submodule.isIdempotentElem_starProjection K

theorem starProjection_isSelfAdjoint : IsSelfAdjoint K.starProjection :=
  isSelfAdjoint_starProjection K

theorem starProjection_swap (f g : H) : ⟪K.starProjection f, g⟫_ℂ = ⟪f, K.starProjection g⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right K f g

theorem norm_starProjection_le : ‖K.starProjection‖ ≤ 1 :=
  Submodule.starProjection_norm_le K

theorem norm_starProjection_apply_le (f : H) : ‖K.starProjection f‖ ≤ ‖f‖ :=
  Submodule.norm_starProjection_apply_le K f

theorem range_starProjection : K.starProjection.range = K :=
  Submodule.range_starProjection K

theorem ker_starProjection : K.starProjection.ker = Kᗮ :=
  Submodule.ker_starProjection K

theorem starProjection_mem (f : H) : K.starProjection f ∈ K :=
  Submodule.coe_mem (K.orthogonalProjectionOnto f)

theorem starProjection_fixes {f : H} (hf : f ∈ K) : K.starProjection f = f :=
  Submodule.starProjection_eq_self_iff.mpr hf

theorem starProjection_isPositive : (K.starProjection).IsPositive := by
  refine ContinuousLinearMap.isPositive_def.mpr ⟨?_, fun f => ?_⟩
  · exact Submodule.starProjection_isSymmetric K
  · exact Submodule.re_inner_starProjection_nonneg K f

/-- For an orthogonal projection, `⟪Pf, f⟫ = ‖Pf‖²`. -/
theorem inner_starProjection_self_eq_normSq (f : H) :
    ⟪K.starProjection f, f⟫_ℂ = (‖K.starProjection f‖ : ℂ) ^ 2 := by
  have hmem : f - K.starProjection f ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have hzero : ⟪K.starProjection f, f - K.starProjection f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hmem _ (starProjection_mem K f)
  calc ⟪K.starProjection f, f⟫_ℂ
      = ⟪K.starProjection f, K.starProjection f + (f - K.starProjection f)⟫_ℂ := by
        rw [add_sub_cancel]
    _ = ⟪K.starProjection f, K.starProjection f⟫_ℂ +
          ⟪K.starProjection f, f - K.starProjection f⟫_ℂ := inner_add_right ..
    _ = ⟪K.starProjection f, K.starProjection f⟫_ℂ := by rw [hzero, add_zero]
    _ = (‖K.starProjection f‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _

end OrthogonalProjection

/-- **The Sonin projector** `S_λ`: the orthogonal projection onto the (closed) Sonin space. -/
def soninProjection (lam : ℝ) : H →L[ℂ] H :=
  ((soninSpace lam : Submodule ℂ H)).starProjection

theorem soninProjection_mem (lam : ℝ) (f : H) : soninProjection lam f ∈ soninSpace lam :=
  starProjection_mem (K := (soninSpace lam : Submodule ℂ H)) f

theorem soninProjection_eq_self {lam : ℝ} {f : H} (hf : f ∈ soninSpace lam) :
    soninProjection lam f = f :=
  starProjection_fixes (K := (soninSpace lam : Submodule ℂ H)) hf

theorem soninProjection_idem (lam : ℝ) : IsIdempotentElem (soninProjection lam) :=
  starProjection_idem (K := (soninSpace lam : Submodule ℂ H))

theorem soninProjection_isSelfAdjoint (lam : ℝ) : IsSelfAdjoint (soninProjection lam) :=
  starProjection_isSelfAdjoint (K := (soninSpace lam : Submodule ℂ H))

theorem inner_soninProjection_left_eq_right (lam : ℝ) (f g : H) :
    ⟪soninProjection lam f, g⟫_ℂ = ⟪f, soninProjection lam g⟫_ℂ :=
  starProjection_swap (K := (soninSpace lam : Submodule ℂ H)) f g

theorem norm_soninProjection_le (lam : ℝ) : ‖soninProjection lam‖ ≤ 1 :=
  norm_starProjection_le (K := (soninSpace lam : Submodule ℂ H))

theorem norm_soninProjection_apply_le (lam : ℝ) (f : H) :
    ‖soninProjection lam f‖ ≤ ‖f‖ :=
  norm_starProjection_apply_le (K := (soninSpace lam : Submodule ℂ H)) f

theorem range_soninProjection (lam : ℝ) :
    (soninProjection lam).range = (soninSpace lam : Submodule ℂ H) :=
  range_starProjection (K := (soninSpace lam : Submodule ℂ H))

theorem ker_soninProjection (lam : ℝ) :
    (soninProjection lam).ker = (soninSpace lam : Submodule ℂ H)ᗮ :=
  ker_starProjection (K := (soninSpace lam : Submodule ℂ H))

/-- The Sonin projector is a positive operator. -/
theorem soninProjection_isPositive (lam : ℝ) : (soninProjection lam).IsPositive :=
  starProjection_isPositive (K := (soninSpace lam : Submodule ℂ H))

/-! ### 5. Theorem 7.1, formal part: the quadratic form of `T S_λ T*` is nonnegative -/

/-- Since `S_λ` is an orthogonal projection, `⟪S_λ f, f⟫ = ‖S_λ f‖²`. -/
theorem inner_soninProjection_self_eq_normSq (lam : ℝ) (f : H) :
    ⟪soninProjection lam f, f⟫_ℂ = (‖soninProjection lam f‖ : ℂ) ^ 2 :=
  inner_starProjection_self_eq_normSq (K := (soninSpace lam : Submodule ℂ H)) f

/-- **Theorem 7.1, formal part.** For every bounded operator `T` and every `f`,
`⟪T (S_λ (T* f)), f⟫ = ‖S_λ (T* f)‖²`. -/
theorem sonin_form_eq_normSq (lam : ℝ) (T : H →L[ℂ] H) (f : H) :
    ⟪T (soninProjection lam (ContinuousLinearMap.adjoint T f)), f⟫_ℂ
      = (‖soninProjection lam (ContinuousLinearMap.adjoint T f)‖ : ℂ) ^ 2 := by
  rw [← ContinuousLinearMap.adjoint_inner_right T
    (soninProjection lam (ContinuousLinearMap.adjoint T f)) f]
  exact inner_soninProjection_self_eq_normSq lam _

/-- **Theorem 7.1, formal part (inequality).** The quadratic form of `T S_λ T*` is
nonnegative; this is (26) with `T = ϑ(g)`. -/
theorem re_sonin_form_nonneg (lam : ℝ) (T : H →L[ℂ] H) (f : H) :
    0 ≤ RCLike.re ⟪T (soninProjection lam (ContinuousLinearMap.adjoint T f)), f⟫_ℂ := by
  rw [sonin_form_eq_normSq]
  have h : RCLike.re ((‖soninProjection lam (ContinuousLinearMap.adjoint T f)‖ : ℂ) ^ 2)
      = ‖soninProjection lam (ContinuousLinearMap.adjoint T f)‖ ^ 2 :=
    RCLike.re_ofReal_pow _ 2
  rw [h]
  exact sq_nonneg _

/-- The operator `T S_λ T*` has a nonnegative quadratic form. -/
theorem sonin_quadraticForm_nonneg (lam : ℝ) (T : H →L[ℂ] H) (f : H) :
    0 ≤ RCLike.re ⟪(T ∘L soninProjection lam ∘L ContinuousLinearMap.adjoint T) f, f⟫_ℂ := by
  simpa only [ContinuousLinearMap.comp_apply] using re_sonin_form_nonneg lam T f

/-- The operator `T S_λ T*` is positive. -/
theorem sonin_comp_isPositive (lam : ℝ) (T : H →L[ℂ] H) :
    (T ∘L soninProjection lam ∘L ContinuousLinearMap.adjoint T).IsPositive :=
  (soninProjection_isPositive lam).conj_adjoint T

end

end SoninL2
