/-
# Fact65XiAgree.lean — dé-axiomatisation de `Xi_complex_agrees`

Remplace l'axiome

    Xi_complex_agrees (t : ℝ) : Xi_complex (t : ℂ) = (Xi_function t : ℂ)

par un théorème. La preuve combine :

* **B1** (`Fact63XiBridge.xiBridge_completedZeta_specialize`) :
  `Λ₀(½+it) = ∫₁^∞ 2·θ(x)·x^{−3/4}·cos(½·t·log x) dx` ;
* **B3** (`Fact64Bounds.integral_ippG`) :
  `∫₁^∞ ippG t = 1/2` ;
* la décomposition de `ippG t` en `Xi_function t + (1/4+t²)·K`, où
  `K = ∫₁^∞ θ(x)·x^{−3/4}·cos(½·t·log x) dx`.

On en tire `(1/4+t²)·K = 1/2 − Xi_function t`, puis l'expression explicite de
`Xi_complex` en fonction de `K` redonne `Xi_function t`.
-/
import RiemannHypothesis.E3Convergence
import RiemannHypothesis.Fact63XiBridge
import RiemannHypothesis.Fact64Bounds

open scoped BigOperators Real Topology
open Complex MeasureTheory Set Filter

noncomputable section

namespace Fact65XiAgree

/-- Décomposition de l'intégrale de `ippG` en `Xi_function + (1/4+t²)·K`. -/
lemma integral_ippG_decomp (t : ℝ) :
    ∫ x in Set.Ioi 1, Fact62Explicit.ippG t x =
      Xi_function t + (1 / 4 + t ^ 2) *
        ∫ x in Set.Ioi 1,
          (x ^ (-3 / 4 : ℝ) * thetaFunction x) *
            Real.cos ((1 / 2) * t * Real.log x) := by
  have h1 := Fact64Bounds.integrableOn_T1 t
  have h2 := Fact64Bounds.integrableOn_T2 t
  have h3 := Fact64Bounds.integrableOn_T3 t
  have hAB : IntegrableOn
      (fun x : ℝ =>
        6 * ((x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x)) +
        4 * ((x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
          Real.cos ((1 / 2) * t * Real.log x))) (Set.Ioi 1) :=
    (h1.const_mul 6).add (h2.const_mul 4)
  have hC : IntegrableOn
      (fun x : ℝ =>
        (1 / 4 + t ^ 2) * ((x ^ (-3 / 4 : ℝ) * thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x))) (Set.Ioi 1) :=
    h3.const_mul (1 / 4 + t ^ 2)
  have h6 : (∫ x in Set.Ioi 1,
        6 * ((x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x))) =
      6 * ∫ x in Set.Ioi 1,
        (x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x) :=
    integral_const_mul 6 _
  have h4 : (∫ x in Set.Ioi 1,
        4 * ((x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
          Real.cos ((1 / 2) * t * Real.log x))) =
      4 * ∫ x in Set.Ioi 1,
        (x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
          Real.cos ((1 / 2) * t * Real.log x) :=
    integral_const_mul 4 _
  have hc : (∫ x in Set.Ioi 1,
        (1 / 4 + t ^ 2) * ((x ^ (-3 / 4 : ℝ) * thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x))) =
      (1 / 4 + t ^ 2) * ∫ x in Set.Ioi 1,
        (x ^ (-3 / 4 : ℝ) * thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x) :=
    integral_const_mul (1 / 4 + t ^ 2) _
  calc
    ∫ x in Set.Ioi 1, Fact62Explicit.ippG t x
        = ∫ x in Set.Ioi 1,
            (6 * ((x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
                Real.cos ((1 / 2) * t * Real.log x)) +
              4 * ((x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
                Real.cos ((1 / 2) * t * Real.log x)) +
              (1 / 4 + t ^ 2) * ((x ^ (-3 / 4 : ℝ) * thetaFunction x) *
                Real.cos ((1 / 2) * t * Real.log x))) := by
          refine setIntegral_congr_fun measurableSet_Ioi ?_
          intro x hx
          exact Fact64Bounds.ippG_eq_sum t x
            (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))
    _ = (∫ x in Set.Ioi 1,
            (6 * ((x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
                Real.cos ((1 / 2) * t * Real.log x)) +
              4 * ((x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
                Real.cos ((1 / 2) * t * Real.log x)))) +
          ∫ x in Set.Ioi 1,
            (1 / 4 + t ^ 2) * ((x ^ (-3 / 4 : ℝ) * thetaFunction x) *
              Real.cos ((1 / 2) * t * Real.log x)) :=
          integral_add hAB hC
    _ = (6 * (∫ x in Set.Ioi 1,
            (x ^ (1 / 4 : ℝ) * deriv thetaFunction x) *
              Real.cos ((1 / 2) * t * Real.log x)) +
          4 * (∫ x in Set.Ioi 1,
            (x ^ (5 / 4 : ℝ) * Fact64IPP.thetaFunction'' x) *
              Real.cos ((1 / 2) * t * Real.log x))) +
        (1 / 4 + t ^ 2) * (∫ x in Set.Ioi 1,
          (x ^ (-3 / 4 : ℝ) * thetaFunction x) *
            Real.cos ((1 / 2) * t * Real.log x)) := by
          rw [integral_add (h1.const_mul 6) (h2.const_mul 4), h6, h4, hc]
    _ = Xi_function t + (1 / 4 + t ^ 2) *
        ∫ x in Set.Ioi 1,
          (x ^ (-3 / 4 : ℝ) * thetaFunction x) *
            Real.cos ((1 / 2) * t * Real.log x) := by
          rw [← Fact64Bounds.Xi_function_eq_integral_T t]

/-- La formule B1, réécrite avec l'intégrale `K`. -/
lemma completedZeta_eq_two_K (t : ℝ) :
    completedRiemannZeta₀ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
      ((2 : ℂ) * (∫ x in Set.Ioi 1,
        (x ^ (-3 / 4 : ℝ) * thetaFunction x) *
          Real.cos ((1 / 2) * t * Real.log x) : ℝ) : ℂ) := by
  rw [xiBridge_completedZeta_specialize t]
  have hcast : (∫ x in Set.Ioi 1,
        Complex.ofReal (2 * thetaFunction x * x ^ (-3 / 4 : ℝ) *
          Real.cos ((1 / 2) * t * Real.log x))) =
      ((∫ x in Set.Ioi 1,
        2 * thetaFunction x * x ^ (-3 / 4 : ℝ) *
          Real.cos ((1 / 2) * t * Real.log x) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast]
  have hR : (2 : ℂ) * ((∫ x in Set.Ioi 1,
        x ^ (-3 / 4 : ℝ) * thetaFunction x *
          Real.cos ((1 / 2) * t * Real.log x) : ℝ) : ℂ) =
      ((∫ x in Set.Ioi 1,
        2 * (x ^ (-3 / 4 : ℝ) * thetaFunction x *
          Real.cos ((1 / 2) * t * Real.log x)) : ℝ) : ℂ) := by
    rw [integral_const_mul]
    push_cast
    ring
  rw [hR]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  ring

end Fact65XiAgree


/-- **Théorème (ex-axiome).** `Xi_complex` restreinte à `ℝ` coïncide avec
`Xi_function` : `Ξ(t) = Xi_function t` pour `t : ℝ`. -/
theorem Xi_complex_agrees (t : ℝ) : Xi_complex (t : ℂ) = (Xi_function t : ℂ) := by
  let K : ℝ := ∫ x in Set.Ioi 1,
    (x ^ (-3 / 4 : ℝ) * thetaFunction x) *
      Real.cos ((1 / 2) * t * Real.log x)
  have hInt : ∫ x in Set.Ioi 1, Fact62Explicit.ippG t x =
      Xi_function t + (1 / 4 + t ^ 2) * K :=
    Fact65XiAgree.integral_ippG_decomp t
  have hB3 : ∫ x in Set.Ioi 1, Fact62Explicit.ippG t x = 1 / 2 :=
    Fact64Bounds.integral_ippG t
  have hK : ((1 / 4 + t ^ 2) * K : ℝ) = 1 / 2 - Xi_function t := by
    linarith
  have hKc : ((1 / 4 + t ^ 2) * K : ℂ) = (1 / 2 : ℂ) - (Xi_function t : ℂ) := by
    have := congrArg (fun z : ℝ => (z : ℂ)) hK
    simpa using this
  have hB1 := Fact65XiAgree.completedZeta_eq_two_K t
  unfold Xi_complex
  rw [hB1]
  change (1 / 2 : ℂ) * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) *
      (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - 1) * (2 * (K : ℂ)) + (1 / 2 : ℂ) =
    (Xi_function t : ℂ)
  calc
    (1 / 2 : ℂ) * ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) *
        (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) - 1) * (2 * (K : ℂ)) + (1 / 2 : ℂ)
        = (1 / 2 : ℂ) - ((1 / 4 + t ^ 2) * K : ℂ) := by
          ring_nf
          rw [Complex.I_sq]
          ring
    _ = (Xi_function t : ℂ) := by
          rw [hKc]
          ring

