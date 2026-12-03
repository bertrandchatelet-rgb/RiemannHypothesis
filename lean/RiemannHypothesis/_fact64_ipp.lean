/-
# _fact64_ipp.lean — IPP préparatoires (historique, hors chaîne)

Fichier **temporaire** de développement : preuves d'intégration par parties
reliant `fact62_completedRiemannZeta₀_symm` / la dérivée de `thetaFunction`
à l'intégrale de Riemann `Xi_function`.

Contenu prévu :
1. dérivée seconde de la fonction θ (`thetaFunction''`) ;
2. identité de constante `−4·ψ'(1) − ψ(1) = 1/2` (équation fonctionnelle) ;
3. première IPP de la forme symétrique de Mellin.

-/
import RiemannHypothesis.Fact62

open scoped BigOperators Real
open Complex MeasureTheory

noncomputable section

namespace Fact64IPP

open Filter

/-! ## 1. Dérivée seconde de la fonction θ -/

/-- Terme général de la série dérivée seconde de θ : `g62'' n y = 0` si `n = 0`,
sinon `(n²π)²·e^{−n²πy}`. -/
def g62'' (n : ℕ) (y : ℝ) : ℝ :=
  if n = 0 then 0 else ((n : ℝ)^2 * π)^2 * Real.exp (-((n : ℝ)^2) * π * y)

/-- Dérivée de chaque terme `g62' n` de la série dérivée première. -/
lemma fact64_g62'_deriv (n : ℕ) (y : ℝ) : HasDerivAt (g62' n) (g62'' n y) y := by
  by_cases hn : n = 0
  · subst n
    change HasDerivAt (fun _ : ℝ => 0) 0 y
    exact hasDerivAt_const y (0 : ℝ)
  · have hg_eq : g62' n = fun z : ℝ => -((n : ℝ)^2) * π * Real.exp (-((n : ℝ)^2) * π * z) := by
      ext z
      simp only [g62']
      rw [ite_eq_right hn]
    have hg''_eq : g62'' n y = ((n : ℝ)^2 * π)^2 * Real.exp (-((n : ℝ)^2) * π * y) := by
      simp only [g62'']
      rw [ite_eq_right hn]
    rw [hg_eq, hg''_eq]
    have hmain := ((hasDerivAt_const_mul (x := y) (-((n : ℝ)^2) * π : ℝ)).exp).const_mul
      (-((n : ℝ)^2) * π : ℝ)
    simpa [mul_comm, mul_left_comm, mul_assoc, pow_two] using hmain

/-- Domination du terme dérivé second `g62'' n y` sur `x / 2 < y`. -/
lemma fact64_g62''_bound (x : ℝ) (n : ℕ) (y : ℝ) (hy : x / 2 < y) :
    ‖g62'' n y‖ ≤ π^2 * (n : ℝ)^4 * Real.exp (-π * (n : ℝ)^2 * (x / 2)) := by
  by_cases hn : n = 0
  · subst n
    norm_num [g62'']
  · have hg'' : g62'' n y = ((n : ℝ)^2 * π)^2 * Real.exp (-((n : ℝ)^2) * π * y) := by
      simp only [g62'']
      rw [ite_eq_right hn]
    have hprod_nonneg : 0 ≤ ((n : ℝ)^2 * π)^2 * Real.exp (-((n : ℝ)^2) * π * y) := by positivity
    have hnorm : ‖g62'' n y‖ = ((n : ℝ)^2 * π)^2 * Real.exp (-((n : ℝ)^2) * π * y) := by
      rw [hg'', Real.norm_eq_abs, abs_of_nonneg hprod_nonneg]
    rw [hnorm]
    have hπnn : 0 ≤ π^2 * (n : ℝ)^4 := by positivity
    have hxy : x / 2 ≤ y := hy.le
    have hle_exp : Real.exp (-((n : ℝ)^2) * π * y) ≤
        Real.exp (-π * (n : ℝ)^2 * (x / 2)) := by
      apply Real.exp_le_exp.mpr
      have harg : π * (n : ℝ)^2 * (x / 2) ≤ π * (n : ℝ)^2 * y :=
        mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ π * (n : ℝ)^2)
      nlinarith [harg]
    have hle_mul : ((n : ℝ)^2 * π)^2 * Real.exp (-((n : ℝ)^2) * π * y) ≤
        π^2 * (n : ℝ)^4 * Real.exp (-π * (n : ℝ)^2 * (x / 2)) := by
      have hcoef : ((n : ℝ)^2 * π)^2 = π^2 * (n : ℝ)^4 := by ring
      rw [hcoef]
      exact mul_le_mul_of_nonneg_left hle_exp hπnn
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle_mul

/-- Sommabilité de la série des dérivées secondes de θ :
`Σ_n (n²π)²·e^{−πn²ε}`. -/
lemma fact64_summable_theta_second_deriv (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => ((n : ℝ)^2 * π)^2 * Real.exp (-π * (n : ℝ)^2 * ε)) := by
  let b : ℝ := π * ε / 2
  have hb : 0 < b := by positivity
  have hθ : Summable (fun n : ℕ => Real.exp (-π * (n : ℝ)^2 * (ε / 2))) :=
    fact62_summable_theta (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun x : ℝ => x ^ (4 : ℝ) * Real.exp (-b * x)) atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 b hb
  have hlim_nat : Tendsto (fun n : ℕ => (n : ℝ) ^ (4 : ℝ) * Real.exp (-b * (n : ℝ))) atTop
      (nhds 0) :=
    hlim.comp tendsto_natCast_atTop_atTop
  have hlt_nat : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (4 : ℝ) * Real.exp (-b * (n : ℝ)) < 1 :=
    hlim_nat.eventually (Iio_mem_nhds zero_lt_one)
  have hle : ∀ᶠ n : ℕ in atTop,
      ‖((n : ℝ)^2 * π)^2 * Real.exp (-π * (n : ℝ)^2 * ε)‖ ≤
        π^2 * Real.exp (-π * (n : ℝ)^2 * (ε / 2)) := by
    filter_upwards [hlt_nat] with n hn
    have hn4 : (n : ℝ)^4 * Real.exp (-b * (n : ℝ)) < 1 := by
      simpa [Real.rpow_natCast] using hn
    have hnn : (n : ℝ) ≤ (n : ℝ)^2 := by
      simpa [pow_two] using (show (n : ℝ) ≤ (n : ℝ) * (n : ℝ) by
        exact_mod_cast (Nat.le_mul_self n))
    have hbneg : -b * (n : ℝ)^2 ≤ -b * (n : ℝ) := by
      have hbpos : 0 ≤ b := hb.le
      nlinarith [mul_le_mul_of_nonneg_left hnn hbpos]
    have hexp_le : Real.exp (-b * (n : ℝ)^2) ≤ Real.exp (-b * (n : ℝ)) :=
      Real.exp_le_exp.mpr hbneg
    have h4e : (n : ℝ)^4 * Real.exp (-b * (n : ℝ)^2) ≤ 1 := by
      have hnonneg4 : 0 ≤ (n : ℝ)^4 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hexp_le hnonneg4
      exact le_trans hmul hn4.le
    have hnonneg : 0 ≤ ((n : ℝ)^2 * π)^2 * Real.exp (-π * (n : ℝ)^2 * ε) := by positivity
    have hpow : ((n : ℝ)^2 * π)^2 = π^2 * (n : ℝ)^4 := by ring
    have hexp_split : Real.exp (-π * (n : ℝ)^2 * ε) =
        Real.exp (-b * (n : ℝ)^2) * Real.exp (-b * (n : ℝ)^2) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [b]
      ring_nf
    calc
      ‖((n : ℝ)^2 * π)^2 * Real.exp (-π * (n : ℝ)^2 * ε)‖
          = ((n : ℝ)^2 * π)^2 * Real.exp (-π * (n : ℝ)^2 * ε) := by
            rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      _ = π^2 * ((n : ℝ)^4 * Real.exp (-b * (n : ℝ)^2)) *
              Real.exp (-b * (n : ℝ)^2) := by
            rw [hpow, hexp_split]
            ring
      _ ≤ π^2 * 1 * Real.exp (-b * (n : ℝ)^2) := by
            gcongr
      _ = π^2 * Real.exp (-π * (n : ℝ)^2 * (ε / 2)) := by
            rw [mul_one]
            congr 1
            dsimp only [b]
            ring_nf
  exact Summable.of_norm_bounded_eventually_nat (hθ.mul_left (π^2)) hle

/-! ## 2. Dérivée seconde de `thetaFunction` -/

/-- Série dérivée première de θ, comme fonction. -/
def thetaFunction' (x : ℝ) : ℝ :=
  ∑' n : ℕ, g62' n x

/-- Série dérivée seconde de θ, comme fonction. -/
def thetaFunction'' (x : ℝ) : ℝ :=
  ∑' n : ℕ, g62'' n x

/-- `thetaFunction' x = deriv thetaFunction x` pour `x > 0`. -/
lemma fact64_thetaFunction'_eq_deriv (x : ℝ) (hx : 0 < x) :
    thetaFunction' x = deriv thetaFunction x := by
  unfold thetaFunction'
  exact (fact62_thetaFunction_deriv x hx).deriv.symm

/-- **Dérivée seconde de θ.** Pour `x > 0`, la série dérivée première `thetaFunction'`
est dérivable en `x`, de dérivée `thetaFunction'' x`. -/
lemma fact64_thetaFunction'_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt thetaFunction' (thetaFunction'' x) x := by
  let u : ℕ → ℝ := fun n => ((n : ℝ)^2 * π)^2 * Real.exp (-π * (n : ℝ)^2 * (x / 2))
  have hu : Summable u := by
    simpa [u] using fact64_summable_theta_second_deriv (x / 2) (half_pos hx)
  have hg : ∀ n y, y ∈ Set.Ioi (x / 2) → HasDerivAt (g62' n) (g62'' n y) y := by
    intro n y _
    exact fact64_g62'_deriv n y
  have hg' : ∀ n y, y ∈ Set.Ioi (x / 2) → ‖g62'' n y‖ ≤ u n := by
    intro n y hy
    have hb := fact64_g62''_bound x n y (Set.mem_Ioi.mp hy)
    convert hb using 1
    dsimp [u]
    ring
  have hy₀ : x ∈ Set.Ioi (x / 2) := Set.mem_Ioi.mpr (half_lt_self hx)
  have hg0 : Summable (fun n : ℕ => g62' n x) := by
    have hb : ∀ᶠ n : ℕ in atTop,
        ‖g62' n x‖ ≤ (n : ℝ)^2 * π * Real.exp (-π * (n : ℝ)^2 * x) := by
      filter_upwards with n
      by_cases hn : n = 0
      · subst n
        norm_num [g62']
      · simp only [g62']
        rw [ite_eq_right hn]
        have hpos : 0 ≤ (n : ℝ)^2 * π * Real.exp (-π * (n : ℝ)^2 * x) := by positivity
        have harg : -((n : ℝ)^2) * π * Real.exp (-((n : ℝ)^2) * π * x) =
            -((n : ℝ)^2 * π * Real.exp (-π * (n : ℝ)^2 * x)) := by
          ring_nf
        rw [harg, Real.norm_eq_abs, abs_neg, abs_of_nonneg hpos]
    exact Summable.of_norm_bounded_eventually_nat (fact62_summable_theta_deriv x hx) hb
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (u := u) (g := g62') (g' := g62'') (t := Set.Ioi (x / 2)) (y₀ := x) (y := x)
    hu isOpen_Ioi isPreconnected_Ioi hg hg' hy₀ hg0 hy₀
  change HasDerivAt (fun z : ℝ => thetaFunction' z) (thetaFunction'' x) x
  simpa only [thetaFunction', thetaFunction''] using hderiv

/-! ## 3. Constante issue de l'équation fonctionnelle -/

/-- La fonction nulle sur `Ioi 0` d'après l'équation fonctionnelle de θ. -/
def fact64_F (x : ℝ) : ℝ :=
  thetaFunction (1 / x) - (Real.sqrt x * thetaFunction x + (Real.sqrt x - 1) / 2)

/-- **Constante de l'IPP.** `−4·ψ'(1) − ψ(1) = 1/2`, obtenue en différentiant
l'équation fonctionnelle de θ en `x = 1`. -/
lemma fact64_theta_deriv_const :
    -4 * deriv thetaFunction 1 - thetaFunction 1 = 1 / 2 := by
  have hθ1 := fact62_thetaFunction_deriv 1 zero_lt_one
  have hF0 : fact64_F =ᶠ[nhds 1] (fun _ : ℝ => 0) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    unfold fact64_F
    exact sub_eq_zero.mpr (fact62_thetaFunction_functional_equation x hx)
  have hderivF : HasDerivAt fact64_F 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hF0
  have hsqrt : HasDerivAt Real.sqrt (1 / 2) 1 := by
    convert Real.hasDerivAt_sqrt (x := (1 : ℝ)) one_ne_zero using 1
    rw [Real.sqrt_one]
    norm_num
  have h_inv : HasDerivAt (fun y : ℝ => 1 / y) (-1) 1 := by
    have h := hasDerivAt_inv (x := (1 : ℝ)) one_ne_zero
    simpa [one_div] using h
  have hA : HasDerivAt (fun x : ℝ => thetaFunction (1 / x)) (-deriv thetaFunction 1) 1 := by
    have hθ1_at : HasDerivAt thetaFunction (∑' n : ℕ, g62' n 1) ((1 : ℝ) / 1) := by
      simpa using hθ1
    have hcomp_raw : HasDerivAt (fun x : ℝ => thetaFunction (1 / x))
        ((∑' n : ℕ, g62' n 1) * (-1)) 1 := by
      exact HasDerivAt.comp 1 hθ1_at h_inv
    have hcomp' : HasDerivAt (fun x : ℝ => thetaFunction (1 / x)) (-(∑' n : ℕ, g62' n 1)) 1 := by
      convert hcomp_raw using 1
      ring
    simpa [hθ1.deriv] using hcomp'
  have hB : HasDerivAt (fun x : ℝ => Real.sqrt x * thetaFunction x)
      (1 / 2 * thetaFunction 1 + Real.sqrt 1 * deriv thetaFunction 1) 1 := by
    have hmul : HasDerivAt (fun x : ℝ => Real.sqrt x * thetaFunction x)
        (1 / 2 * thetaFunction 1 + Real.sqrt 1 * (∑' n : ℕ, g62' n 1)) 1 := by
      exact hsqrt.mul hθ1
    simpa [hθ1.deriv] using hmul
  have hC : HasDerivAt (fun x : ℝ => (Real.sqrt x - 1) / 2) (1 / 4) 1 := by
    have hnum : HasDerivAt (fun x : ℝ => Real.sqrt x - 1) (1 / 2 - 0) 1 := by
      exact hsqrt.sub (hasDerivAt_const (1 : ℝ) (1 : ℝ))
    have hdiv : HasDerivAt (fun x : ℝ => (Real.sqrt x - 1) / 2) ((1 / 2 - 0) / 2) 1 := by
      exact hnum.div_const 2
    convert hdiv using 1
    norm_num
  have hFexp : HasDerivAt fact64_F
      (-deriv thetaFunction 1 -
        (1 / 2 * thetaFunction 1 + Real.sqrt 1 * deriv thetaFunction 1 + 1 / 4)) 1 := by
    unfold fact64_F
    exact hA.sub (hB.add hC)
  have hd0 : -deriv thetaFunction 1 -
      (1 / 2 * thetaFunction 1 + Real.sqrt 1 * deriv thetaFunction 1 + 1 / 4) = 0 :=
    hFexp.unique hderivF
  rw [Real.sqrt_one] at hd0
  nlinarith [hd0]

end Fact64IPP
