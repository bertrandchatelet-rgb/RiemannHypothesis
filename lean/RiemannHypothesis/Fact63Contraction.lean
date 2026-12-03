/-
# Fact63Contraction.lean — de-axiomatizing `prolateEigenvalue_le_one`

This file turns the axiom `prolateEigenvalue_le_one` (the non-strict contraction
bound `λ_n(c) ≤ 1` of Fact 6.3) into a **theorem**, via the "product of two
orthogonal projections" route of Appendix E.1:

  concentration operator K_c = P_{[-1,1]} ∘ Q_c ∘ P_{[-1,1]}  (a contraction)
      ⟹  Galerkin quadratic form ≤ ‖v‖²
      ⟹  every Galerkin eigenvalue ≤ 1.

Only two classical inputs remain as named axioms (the two places where Fourier
analysis enters):

  * `concentration_operator_contractive` : ⟨K_c f, f⟩ ≤ ⟨f, f⟩ on L²([-1,1])
    (equivalently K_c is a product of two orthogonal projections — Plancherel);
  * `hermite_combination_bessel` : ‖Σ v_i h_i‖²_{L²([-1,1])} ≤ Σ v_i²
    (the Hermite functions are orthonormal in L²(ℝ)).

Everything else — the ½-symmetrization lifting, the bilinearity bridge between
the Galerkin matrix and the operator, and the eigenvalue bound from the Rayleigh
quotient — is **proved**, with no `sorry`.
-/
import RiemannHypothesis.Axioms
import RiemannHypothesis.SlepianPollakLandau

open Real
open Filter
open MeasureTheory
open scoped Topology
open scoped InnerProductSpace

/-! ### 1. Eigenvalue bound from the Rayleigh quotient (proved, general) -/

/-- For a linear map with Rayleigh quotient bounded by `C·‖x‖²`, every real
eigenvalue is `≤ C`. Mirrors mathlib's `eigenvalue_nonneg_of_nonneg`. -/
theorem eigenvalue_le_of_rayleigh_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E} {μ C : ℝ}
    (hμ : Module.End.HasEigenvalue T μ)
    (hle : ∀ x, ⟪x, T x⟫_ℝ ≤ C * ‖x‖ ^ 2) : μ ≤ C := by
  obtain ⟨v, hv₁, hv₂⟩ := hμ.exists_hasEigenvector
  have hpos : 0 < ‖v‖ ^ 2 := by
    simpa only [sq_pos_iff, norm_ne_zero_iff] using hv₂
  have hv_apply : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv₁
  have hv_eq : ⟪v, T v⟫_ℝ = μ * ‖v‖ ^ 2 := by
    simpa using inner_product_apply_eigenvector hv_apply
  have hμv : μ * ‖v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    rw [← hv_eq]
    exact hle v
  exact le_of_mul_le_mul_right hμv hpos

/-! ### 2. The two classical inputs (Plancherel / Bessel) — declared in `Axioms.lean` -/

/-! ### 2bis. Lifting the ½-symmetrization (proved) -/

/-- The first symmetrization summand equals the operator quadratic form:
`∫∫ K(x,y) (h_i(x)·h_j(y)) = ⟨K_c h_i, h_j⟩`. -/
lemma galerkinFirstTerm_eq (c : ℝ) (i j : ℕ) :
    (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y)) =
      concentrationInner (concentrationOperator c (hermiteFunction i)) (hermiteFunction j) := by
  calc
    (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y))
        = concentrationInner (hermiteFunction i) (concentrationOperator c (hermiteFunction j)) := by
          unfold concentrationInner concentrationOperator
          apply intervalIntegral.integral_congr
          intro x _
          change (∫ (y : ℝ) in (-1 : ℝ)..1, concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y)) =
            hermiteFunction i x * ∫ (y : ℝ) in (-1 : ℝ)..1, concentrationKernel c x y * hermiteFunction j y
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro y _
          ring
    _ = concentrationInner (concentrationOperator c (hermiteFunction i)) (hermiteFunction j) :=
          (concentrationOperator_selfAdjoint c (hermiteFunction i) (hermiteFunction j)
            (concentrationIntegrand_integrable c i j)).symm

/-- The second symmetrization summand equals the same quadratic form:
`∫∫ K(x,y) (h_j(x)·h_i(y)) = ⟨K_c h_i, h_j⟩`. -/
lemma galerkinSecondTerm_eq (c : ℝ) (i j : ℕ) :
    (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        concentrationKernel c x y * (hermiteFunction j x * hermiteFunction i y)) =
      concentrationInner (concentrationOperator c (hermiteFunction i)) (hermiteFunction j) := by
  calc
    (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        concentrationKernel c x y * (hermiteFunction j x * hermiteFunction i y))
        = concentrationInner (concentrationOperator c (hermiteFunction j)) (hermiteFunction i) :=
          galerkinFirstTerm_eq c j i
    _ = concentrationInner (concentrationOperator c (hermiteFunction i)) (hermiteFunction j) :=
          (concentrationInner_K_symm c i j).symm

/-- The kernel `y ↦ K_c(x,y)` is measurable for fixed `x`. -/
lemma concentrationKernel_measurable_fixed (c x : ℝ) :
    Measurable (fun y : ℝ => concentrationKernel c x y) := by
  unfold concentrationKernel
  have hsub : Continuous (fun y : ℝ => c * (x - y)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have hsin : Measurable (fun y : ℝ => Real.sin (c * (x - y))) :=
    continuous_sin.measurable.comp hsub.measurable
  have hpi : Measurable (fun y : ℝ => Real.pi * (x - y)) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).measurable
  exact hsin.div hpi

/-- The kernel `y ↦ K_c(x,y)·h_j(y)` is interval-integrable in `y` (bounded by
`|c|/π · M_j` on the interval, measurable). -/
lemma concentrationKernel_hermite_intervalIntegrable (c : ℝ) (j : ℕ) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ => concentrationKernel c x y * hermiteFunction j y)
      volume (-1) 1 := by
  rw [intervalIntegrable_iff]
  rcases hermiteFunction_bounded_on_Ioc j with ⟨M, hM⟩
  have hmeas : Measurable (fun y : ℝ => concentrationKernel c x y * hermiteFunction j y) :=
    (concentrationKernel_measurable_fixed c x).mul (hermiteFunction_continuous j).measurable
  have hbdd : ∀ᵐ y ∂(volume.restrict (Set.uIoc (-1 : ℝ) 1)),
      ‖concentrationKernel c x y * hermiteFunction j y‖ ≤ (|c| / Real.pi) * M := by
    rw [MeasureTheory.ae_restrict_iff (measurableSet_le hmeas.norm measurable_const)]
    apply MeasureTheory.ae_of_all
    intro y hy
    have hKb : |concentrationKernel c x y| ≤ |c| / Real.pi := concentrationKernel_bounded c x y
    have hy' : y ∈ Set.Ioc (-1 : ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hy
    have hh : |hermiteFunction j y| ≤ M := hM y hy'
    have h0 : 0 ≤ |c| / Real.pi := div_nonneg (abs_nonneg _) Real.pi_pos.le
    calc
      ‖concentrationKernel c x y * hermiteFunction j y‖
          = |concentrationKernel c x y| * |hermiteFunction j y| := by
            rw [Real.norm_eq_abs, abs_mul]
      _ ≤ (|c| / Real.pi) * M := mul_le_mul hKb hh (abs_nonneg _) h0
  have hfinite : volume (Set.uIoc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    simp [Real.volume_Ioc]
  exact MeasureTheory.Measure.integrableOn_of_bounded hfinite hmeas.aestronglyMeasurable hbdd

/-- **Inner linearity (proved).** `∫ y (f + g) = ∫ y f + ∫ y g` for the two
symmetrization summands, with the `IntervalIntegrable` side-conditions discharged
by `concentrationKernel_hermite_intervalIntegrable`. -/
lemma galerkin_inner_split (c : ℝ) (i j : ℕ) (x : ℝ) :
    (∫ y in (-1 : ℝ)..1, concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y) +
        concentrationKernel c x y * (hermiteFunction j x * hermiteFunction i y)) =
      (∫ y in (-1 : ℝ)..1, concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y)) +
      (∫ y in (-1 : ℝ)..1, concentrationKernel c x y * (hermiteFunction j x * hermiteFunction i y)) := by
  have hf : IntervalIntegrable
      (fun y : ℝ => concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y))
      volume (-1) 1 := by
    simpa [mul_left_comm] using
      (concentrationKernel_hermite_intervalIntegrable c j x).const_mul (hermiteFunction i x)
  have hg : IntervalIntegrable
      (fun y : ℝ => concentrationKernel c x y * (hermiteFunction j x * hermiteFunction i y))
      volume (-1) 1 := by
    simpa [mul_left_comm] using
      (concentrationKernel_hermite_intervalIntegrable c i x).const_mul (hermiteFunction j x)
  rw [intervalIntegral.integral_add hf hg]

/-- The **integrated** kernel `x ↦ ∫ y, K_c(x,y)·h_i(x)·h_j(y)` is interval-integrable
in `x` (bounded by `|c|/π·Mi·Mj·2`, and strongly measurable by the parametric
Bochner-integral measurability `StronglyMeasurable.integral_prod_right`). -/
lemma concentrationKernel_hermite_integrated_intervalIntegrable (c : ℝ) (i j : ℕ) :
    IntervalIntegrable (fun x : ℝ => ∫ y in (-1 : ℝ)..1,
        concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y))
      volume (-1) 1 := by
  rw [intervalIntegrable_iff]
  rcases hermiteFunction_bounded_on_Ioc i with ⟨Mi, hMi⟩
  rcases hermiteFunction_bounded_on_Ioc j with ⟨Mj, hMj⟩
  have hf : StronglyMeasurable (fun p : ℝ × ℝ =>
      concentrationKernel c p.1 p.2 * (hermiteFunction i p.1 * hermiteFunction j p.2)) :=
    ((concentrationKernel_measurable c).mul
      (((hermiteFunction_continuous i).measurable.comp measurable_fst).mul
        ((hermiteFunction_continuous j).measurable.comp measurable_snd))).stronglyMeasurable
  have hint : StronglyMeasurable (fun x : ℝ => ∫ y : ℝ,
      concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y) ∂boxMeasure) :=
    hf.integral_prod_right (ν := boxMeasure)
  have hconv : ∀ x : ℝ, ∫ y : ℝ,
      concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y) ∂boxMeasure =
      ∫ y in (-1 : ℝ)..1, concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y) := by
    intro x
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ∫ y in (-1 : ℝ)..1,
      concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y)) volume := by
    simpa [hconv] using hint.aestronglyMeasurable
  have hmeasSet : MeasurableSet {x : ℝ | ‖∫ y in (-1 : ℝ)..1,
      concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y)‖ ≤
        (|c| / Real.pi) * Mi * Mj * 2} := by
    have hset := measurableSet_le (StronglyMeasurable.measurable hint.norm) (measurable_const :
      Measurable (fun _ : ℝ => (|c| / Real.pi) * Mi * Mj * 2))
    simpa [hconv] using hset
  have hbdd : ∀ᵐ x ∂(volume.restrict (Set.uIoc (-1 : ℝ) 1)),
      ‖∫ y in (-1 : ℝ)..1, concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y)‖ ≤
        (|c| / Real.pi) * Mi * Mj * 2 := by
    rw [MeasureTheory.ae_restrict_iff hmeasSet]
    apply MeasureTheory.ae_of_all
    intro x hx
    have hx' : x ∈ Set.Ioc (-1 : ℝ) 1 := by
      simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hx
    have hxabs : ∀ y ∈ Set.uIoc (-1 : ℝ) 1,
        ‖concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y)‖ ≤
          (|c| / Real.pi) * Mi * Mj := by
      intro y hy
      have hy' : y ∈ Set.Ioc (-1 : ℝ) 1 := by
        simpa [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hy
      have hKb : |concentrationKernel c x y| ≤ |c| / Real.pi := concentrationKernel_bounded c x y
      have hix : |hermiteFunction i x| ≤ Mi := hMi x hx'
      have hjy : |hermiteFunction j y| ≤ Mj := hMj y hy'
      have h0K : 0 ≤ |c| / Real.pi := div_nonneg (abs_nonneg _) Real.pi_pos.le
      have h01 : 0 ≤ |concentrationKernel c x y| * |hermiteFunction i x| :=
        mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have h02 : 0 ≤ (|c| / Real.pi) * Mi := mul_nonneg h0K (le_trans (abs_nonneg _) hix)
      calc
        ‖concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y)‖
            = |concentrationKernel c x y| * |hermiteFunction i x| * |hermiteFunction j y| := by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
        _ ≤ (|c| / Real.pi) * Mi * Mj := by
              exact mul_le_mul (mul_le_mul hKb hix (abs_nonneg _) h0K) hjy (abs_nonneg _) h02
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y => concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y))
      (a := -1) (b := 1) (C := (|c| / Real.pi) * Mi * Mj) hxabs
    simpa [show |(1 : ℝ) + 1| = 2 by norm_num] using hn
  have hfinite : volume (Set.uIoc (-1 : ℝ) 1) ≠ ⊤ := by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    simp [Real.volume_Ioc]
  exact MeasureTheory.Measure.integrableOn_of_bounded hfinite hmeas hbdd

/-- **The ½-symmetrization in `prolateGalerkinMatrix` is redundant**: the `(i,j)`
entry equals `⟨K_c h_i, h_j⟩`. Proved from the inner/outer linearity of the
interval integral (`galerkin_inner_split` + `integral_add` with
`concentrationKernel_hermite_integrated_intervalIntegrable`) and the Fubini +
kernel-symmetry lifting (`galerkinFirstTerm_eq`, `galerkinSecondTerm_eq`). -/
lemma prolateGalerkinMatrix_apply (N : ℕ) (c : ℝ) (i j : Fin N) :
    prolateGalerkinMatrix N c i j =
      concentrationInner (concentrationOperator c (hermiteFunction i)) (hermiteFunction j) := by
  unfold prolateGalerkinMatrix
  have hsplit : (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y +
          hermiteFunction j x * hermiteFunction i y)) =
      (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        concentrationKernel c x y * (hermiteFunction i x * hermiteFunction j y)) +
      (∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        concentrationKernel c x y * (hermiteFunction j x * hermiteFunction i y)) := by
    simp_rw [mul_add]
    rw [intervalIntegral.integral_congr (fun x _ => galerkin_inner_split c i j x)]
    rw [intervalIntegral.integral_add
      (concentrationKernel_hermite_integrated_intervalIntegrable c i j)
      (concentrationKernel_hermite_integrated_intervalIntegrable c j i)]
  rw [hsplit, galerkinFirstTerm_eq c i j, galerkinSecondTerm_eq c i j]
  ring

/-- Linearity of the concentration operator over a finite Hermite combination:
`K_c (∑ vᵢ hᵢ)(x) = ∑ vᵢ · K_c hᵢ(x)`. -/
lemma concentrationOperator_sum (N : ℕ) (c : ℝ) (v : Fin N → ℝ) (x : ℝ) :
    concentrationOperator c (fun y => ∑ i : Fin N, v i * hermiteFunction i y) x =
      ∑ i : Fin N, v i * concentrationOperator c (hermiteFunction i) x := by
  unfold concentrationOperator
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_congr (fun y _ =>
      mul_left_comm (concentrationKernel c x y) (v i) (hermiteFunction i y))]
    rw [intervalIntegral.integral_const_mul]
  · intro i _
    simpa [mul_left_comm] using
      (concentrationKernel_hermite_intervalIntegrable c i x).const_mul (v i)

/-- The product `x ↦ (K_c hᵢ)(x) · h_j(x)` is interval-integrable: it is (up to
`mul_comm` and `integral_const_mul`) the integrated kernel of
`concentrationKernel_hermite_integrated_intervalIntegrable c j i`. -/
lemma concentrationOperator_hermite_intervalIntegrable (c : ℝ) (i j : ℕ) :
    IntervalIntegrable (fun x : ℝ =>
      concentrationOperator c (hermiteFunction i) x * hermiteFunction j x) volume (-1) 1 := by
  have hfg : (fun x : ℝ => ∫ y in (-1 : ℝ)..1,
      concentrationKernel c x y * (hermiteFunction j x * hermiteFunction i y)) =
      (fun x : ℝ => concentrationOperator c (hermiteFunction i) x * hermiteFunction j x) := by
    funext x
    unfold concentrationOperator
    rw [intervalIntegral.integral_congr (fun y _ =>
      mul_left_comm (concentrationKernel c x y) (hermiteFunction j x) (hermiteFunction i y))]
    rw [intervalIntegral.integral_const_mul]
    rw [mul_comm]
  simpa [hfg] using concentrationKernel_hermite_integrated_intervalIntegrable c j i

/-- **Bilinearity of the quadratic form on a finite Hermite combination**:
`⟨K_c (∑ vᵢ hᵢ), ∑ vⱼ hⱼ⟩ = ∑ᵢⱼ vᵢ vⱼ ⟨K_c hᵢ, hⱼ⟩`. -/
lemma concentrationInner_K_sum (N : ℕ) (c : ℝ) (v : Fin N → ℝ) :
    concentrationInner
        (concentrationOperator c (fun x => ∑ i : Fin N, v i * hermiteFunction i x))
        (fun x => ∑ i : Fin N, v i * hermiteFunction i x) =
      ∑ i : Fin N, ∑ j : Fin N, v i * v j *
        concentrationInner (concentrationOperator c (hermiteFunction i)) (hermiteFunction j) := by
  unfold concentrationInner
  calc
    (∫ x in (-1 : ℝ)..1,
        concentrationOperator c (fun y => ∑ i : Fin N, v i * hermiteFunction i y) x *
          (∑ j : Fin N, v j * hermiteFunction j x))
        = ∫ x in (-1 : ℝ)..1,
            (∑ i : Fin N, v i * concentrationOperator c (hermiteFunction i) x) *
              (∑ j : Fin N, v j * hermiteFunction j x) := by
              simp only [concentrationOperator_sum]
    _ = ∑ i : Fin N, ∑ j : Fin N, v i * v j *
          concentrationInner (concentrationOperator c (hermiteFunction i)) (hermiteFunction j) := by
          have hInner : ∀ i j : Fin N, IntervalIntegrable (fun x : ℝ =>
              (v i * concentrationOperator c (hermiteFunction i) x) * (v j * hermiteFunction j x))
              volume (-1) 1 := by
            intro i j
            simpa [mul_left_comm, mul_assoc, mul_comm] using
              (concentrationOperator_hermite_intervalIntegrable c i j).const_mul (v i * v j)
          have hOuter : ∀ i : Fin N, IntervalIntegrable (fun x : ℝ =>
              ∑ j : Fin N, (v i * concentrationOperator c (hermiteFunction i) x) *
                (v j * hermiteFunction j x)) volume (-1) 1 := by
            intro i
            let f : Fin N → ℝ → ℝ := fun j x =>
              (v i * concentrationOperator c (hermiteFunction i) x) * (v j * hermiteFunction j x)
            have hsum : IntervalIntegrable (∑ j : Fin N, f j) volume (-1) 1 :=
              IntervalIntegrable.sum (Finset.univ : Finset (Fin N)) (fun j _ => hInner i j)
            convert hsum using 1
            funext x
            simp [f, Finset.sum_apply]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [intervalIntegral.integral_finsetSum (fun i _ => hOuter i)]
          apply Finset.sum_congr rfl
          intro i _
          rw [intervalIntegral.integral_finsetSum (fun j _ => hInner i j)]
          apply Finset.sum_congr rfl
          intro j _
          have hpt : ∀ x, (v i * concentrationOperator c (hermiteFunction i) x) *
              (v j * hermiteFunction j x) =
              (v i * v j) * (concentrationOperator c (hermiteFunction i) x * hermiteFunction j x) := by
            intro x
            ring
          rw [intervalIntegral.integral_congr (fun x _ => hpt x)]
          rw [intervalIntegral.integral_const_mul]
          rfl

/-! ### 3. The bridge: Galerkin quadratic form = operator quadratic form -/

/-- **The bridge (proved).** The Galerkin matrix represents the concentration
operator's quadratic form on the Hermite span: `⟨v, G v⟩ = ⟨K_c f, f⟩`,
`f = Σᵢ vᵢ hᵢ`. Proved from `prolateGalerkinMatrix_apply` (the ½-lifting) and
`concentrationInner_K_sum` (the bilinearity), with no axioms. -/
theorem galerkin_quadratic_form_eq (N : ℕ) (c : ℝ) (v : Fin N → ℝ) :
    dotProduct v ((prolateGalerkinMatrix N c).mulVec v) =
      concentrationInner
        (concentrationOperator c (fun x => ∑ i : Fin N, v i * hermiteFunction i x))
        (fun x => ∑ i : Fin N, v i * hermiteFunction i x) := by
  rw [concentrationInner_K_sum]
  have hLHS : dotProduct v ((prolateGalerkinMatrix N c).mulVec v) =
      ∑ i : Fin N, ∑ j : Fin N, v i * v j * prolateGalerkinMatrix N c i j := by
    simp only [dotProduct, Matrix.mulVec]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hLHS]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [prolateGalerkinMatrix_apply]

/-! ### 4. Galerkin contraction and the eigenvalue bound (proved) -/

/-- The Galerkin matrix is a contraction: `⟨v, G v⟩ ≤ ‖v‖²` (equivalently
`≤ Σᵢ vᵢ²`). Proved from the bridge + the two classical axioms. -/
lemma galerkin_rayleigh_le_one (N : ℕ) (c : ℝ) (v : Fin N → ℝ) :
    dotProduct v ((prolateGalerkinMatrix N c).mulVec v) ≤ ∑ i : Fin N, v i * v i := by
  let f : ℝ → ℝ := fun x => ∑ i : Fin N, v i * hermiteFunction i x
  have h1 := galerkin_quadratic_form_eq N c v
  have h2 := concentration_operator_contractive c f
  have h3 := hermite_combination_bessel N v
  calc
    dotProduct v ((prolateGalerkinMatrix N c).mulVec v)
        = concentrationInner (concentrationOperator c f) f := h1
    _ ≤ concentrationInner f f := h2
    _ ≤ ∑ i : Fin N, v i * v i := h3

/-- **Theorem (de-axiomatization of `prolateEigenvalue_le_one`).** Every Galerkin
eigenvalue `prolateEigenvalue n c` is `≤ 1`. Proved from the Rayleigh bound
`eigenvalue_le_of_rayleigh_le` and the Galerkin contraction
`galerkin_rayleigh_le_one`; the only remaining classical inputs are
`concentration_operator_contractive` (Plancherel) and `hermite_combination_bessel`
(Bessel), together with the formal bridge `galerkin_quadratic_form_eq`. -/
theorem prolate_eigenvalue_le_one (c : ℝ) (_hc : 0 < c) (n : ℕ) :
    prolateEigenvalue n c ≤ 1 := by
  let N : ℕ := n + 1
  have hEV : Module.End.HasEigenvalue
      ((prolateGalerkinMatrix N c).toEuclideanLin) (prolateEigenvalue n c) := by
    simpa [N, prolateEigenvalue] using
      (galerkin_toEuclideanLin_isSymmetric (n + 1) c).hasEigenvalue_eigenvalues
        (finrank_euclideanSpace_fin) ⟨n, Nat.lt_succ_self n⟩
  refine eigenvalue_le_of_rayleigh_le (C := 1) hEV ?_
  intro v
  calc
    ⟪v, (prolateGalerkinMatrix N c).toEuclideanLin v⟫_ℝ
        = dotProduct (v.ofLp) ((prolateGalerkinMatrix N c).mulVec (v.ofLp)) := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin]
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp
          rw [dotProduct_comm]
    _ ≤ ∑ i : Fin N, v.ofLp i * v.ofLp i :=
          galerkin_rayleigh_le_one N c (v.ofLp)
    _ = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq v]
          simp [pow_two]
    _ = 1 * ‖v‖ ^ 2 := by ring
