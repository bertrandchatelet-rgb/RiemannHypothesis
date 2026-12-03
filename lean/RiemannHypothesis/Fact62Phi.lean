/-
# Fact62Phi.lean — le noyau explicite `Φ` de Riemann et sa symétrie

Ce fichier prépare la dé-axiomatisation de
`fact62_Xi_is_Fourier_of_riemannPhi`.

On y définit le noyau sous la forme différentielle

    Φ(v) = 2 e^{9v/2} θ''(e^{2v}) + 3 e^{5v/2} θ'(e^{2v}),

où `θ = thetaFunction = Σ_{n≥1} e^{-πn²x}`.  C'est la forme qui apparaît
directement dans l'intégrale de Riemann après le changement de variable
`x = e^{2v}`.  On y joint les deux équations fonctionnelles dérivées de θ
(obtenues en différentiant `θ(1/x) = √x θ(x) + (√x-1)/2`) et la symétrie

    Φ(-v) = Φ(v).

La série `riemannPhi` de `ZetaFunction.lean` coïncide avec `Φ` pour `v > 0`
(c'est l'identité de séries démontrée plus loin dans le chantier) ; la forme
différentielle est celle qui rend la symétrie et l'intégrabilité accessibles.
-/

import RiemannHypothesis.Fact64Bounds

open scoped BigOperators Real Topology
open MeasureTheory

noncomputable section

namespace Fact62Phi

/-- Le noyau `Φ` de Riemann, sous forme différentielle. -/
noncomputable def Phi (v : ℝ) : ℝ :=
  2 * Real.exp ((9 / 2 : ℝ) * v) * Fact64IPP.thetaFunction'' (Real.exp (2 * v)) +
    3 * Real.exp ((5 / 2 : ℝ) * v) * deriv thetaFunction (Real.exp (2 * v))

/-- Dérivée de θ en `1/x`, exprimée en fonction de θ, θ' en `x`.
C'est l'équation fonctionnelle dérivée une fois. -/
lemma theta_deriv_inv (x : ℝ) (hx : 0 < x) :
    deriv thetaFunction (1 / x) =
      - (1 / 2) * x ^ (3 / 2 : ℝ) * thetaFunction x -
        x ^ (5 / 2 : ℝ) * deriv thetaFunction x -
        (1 / 4) * x ^ (3 / 2 : ℝ) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h_inv : HasDerivAt (fun y : ℝ => 1 / y) (-(x ^ 2)⁻¹) x := by
    simpa using hasDerivAt_inv hx0
  have hθ_inv0 := fact62_thetaFunction_deriv (1 / x) (one_div_pos.mpr hx)
  have hcomp : HasDerivAt (fun y : ℝ => thetaFunction (1 / y))
      ((∑' n : ℕ, g62' n (1 / x)) * (-(x ^ 2)⁻¹)) x :=
    hθ_inv0.comp x h_inv
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt hx0
  have hθ0 := fact62_thetaFunction_deriv x hx
  have hA : HasDerivAt (fun y : ℝ => Real.sqrt y * thetaFunction y)
      (1 / (2 * Real.sqrt x) * thetaFunction x +
        Real.sqrt x * (∑' n : ℕ, g62' n x)) x :=
    hsqrt.mul hθ0
  have hB : HasDerivAt (fun y : ℝ => (Real.sqrt y - 1) / 2)
      (1 / (2 * Real.sqrt x) / 2) x :=
    (hsqrt.sub_const 1).div_const 2
  have hR : HasDerivAt
      (fun y : ℝ => Real.sqrt y * thetaFunction y + (Real.sqrt y - 1) / 2)
      (1 / (2 * Real.sqrt x) * thetaFunction x +
        Real.sqrt x * (∑' n : ℕ, g62' n x) + (1 / (2 * Real.sqrt x)) / 2) x :=
    hA.add hB
  have hR' : HasDerivAt (fun y : ℝ => thetaFunction (1 / y))
      (1 / (2 * Real.sqrt x) * thetaFunction x +
        Real.sqrt x * (∑' n : ℕ, g62' n x) + (1 / (2 * Real.sqrt x)) / 2) x := by
    refine hR.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact fact62_thetaFunction_functional_equation y hy
  have heq := hcomp.unique hR'
  -- `heq` porte sur les séries ; on le réécrit avec `deriv θ`.
  have heq' : deriv thetaFunction (1 / x) * (-(x ^ 2)⁻¹) =
      1 / (2 * Real.sqrt x) * thetaFunction x +
        Real.sqrt x * deriv thetaFunction x + (1 / (2 * Real.sqrt x)) / 2 := by
    have hθ_inv_eq : (∑' n : ℕ, g62' n (1 / x)) = deriv thetaFunction (1 / x) :=
      hθ_inv0.deriv.symm
    have hθ_eq : (∑' n : ℕ, g62' n x) = deriv thetaFunction x :=
      hθ0.deriv.symm
    rw [hθ_inv_eq, hθ_eq] at heq
    exact heq
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hcancel : (-(x ^ 2)⁻¹) * (-(x ^ 2)) = 1 := by
    field_simp [hx2]
  have hsolve : deriv thetaFunction (1 / x) =
      -(x ^ 2) * (1 / (2 * Real.sqrt x) * thetaFunction x +
        Real.sqrt x * deriv thetaFunction x + (1 / (2 * Real.sqrt x)) / 2) := by
    calc
      deriv thetaFunction (1 / x)
          = (deriv thetaFunction (1 / x) * (-(x ^ 2)⁻¹)) * (-(x ^ 2)) := by
            rw [mul_assoc, hcancel, mul_one]
      _ = (1 / (2 * Real.sqrt x) * thetaFunction x +
            Real.sqrt x * deriv thetaFunction x + (1 / (2 * Real.sqrt x)) / 2) *
              (-(x ^ 2)) := by rw [heq']
      _ = -(x ^ 2) * (1 / (2 * Real.sqrt x) * thetaFunction x +
            Real.sqrt x * deriv thetaFunction x + (1 / (2 * Real.sqrt x)) / 2) := by
            ring
  have hx32 : x ^ 2 / Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    rw [div_eq_iff hsx.ne', Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  have hx52 : x ^ 2 * Real.sqrt x = x ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add hx]
    norm_num
  have hR : -(x ^ 2) * (1 / (2 * Real.sqrt x) * thetaFunction x +
        Real.sqrt x * deriv thetaFunction x + (1 / (2 * Real.sqrt x)) / 2) =
      - (1 / 2) * (x ^ 2 / Real.sqrt x) * thetaFunction x -
        (x ^ 2 * Real.sqrt x) * deriv thetaFunction x -
        (1 / 4) * (x ^ 2 / Real.sqrt x) := by
    field_simp [hsx.ne']
    ring
  rw [hsolve, hR, hx32, hx52]

/-- Dérivée seconde de θ en `1/x`, exprimée en fonction de θ, θ', θ'' en `x`.
C'est l'équation fonctionnelle dérivée deux fois. -/
lemma theta_deriv_inv2 (x : ℝ) (hx : 0 < x) :
    deriv (deriv thetaFunction) (1 / x) =
      (3 / 4) * x ^ (5 / 2 : ℝ) * thetaFunction x +
        3 * x ^ (7 / 2 : ℝ) * deriv thetaFunction x +
        x ^ (9 / 2 : ℝ) * Fact64IPP.thetaFunction'' x +
        (3 / 8) * x ^ (5 / 2 : ℝ) := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have h_inv : HasDerivAt (fun y : ℝ => 1 / y) (-(x ^ 2)⁻¹) x := by
    simpa using hasDerivAt_inv hx0
  have hC_inv : HasDerivAt (deriv thetaFunction)
      (Fact64IPP.thetaFunction'' (1 / x)) (1 / x) :=
    Fact62Explicit.hasDerivAt_deriv_thetaFunction (1 / x) (one_div_pos.mpr hx)
  have hcomp : HasDerivAt (fun y : ℝ => deriv thetaFunction (1 / y))
      (Fact64IPP.thetaFunction'' (1 / x) * (-(x ^ 2)⁻¹)) x :=
    hC_inv.comp x h_inv
  have hp32 : HasDerivAt (fun y : ℝ => y ^ (3 / 2 : ℝ))
      ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) x := by
    have h := Real.hasDerivAt_rpow_const (x := x) (p := (3 / 2 : ℝ)) (Or.inl hx0)
    convert h using 1
    norm_num
  have hp52 : HasDerivAt (fun y : ℝ => y ^ (5 / 2 : ℝ))
      ((5 / 2 : ℝ) * x ^ (3 / 2 : ℝ)) x := by
    have h := Real.hasDerivAt_rpow_const (x := x) (p := (5 / 2 : ℝ)) (Or.inl hx0)
    convert h using 1
    norm_num
  have hθ0 := fact62_thetaFunction_deriv x hx
  have hB : HasDerivAt (deriv thetaFunction) (Fact64IPP.thetaFunction'' x) x :=
    Fact62Explicit.hasDerivAt_deriv_thetaFunction x hx
  have hterm1 : HasDerivAt
      (fun y : ℝ => - (1 / 2) * y ^ (3 / 2 : ℝ) * thetaFunction y)
      (- (1 / 2) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * thetaFunction x +
        x ^ (3 / 2 : ℝ) * (∑' n : ℕ, g62' n x))) x := by
    have h := (hp32.const_mul (-(1 / 2))).mul hθ0
    have hf : (fun y : ℝ => - (1 / 2) * y ^ (3 / 2 : ℝ) * thetaFunction y) =ᶠ[nhds x]
        ((fun y : ℝ => - (1 / 2) * y ^ (3 / 2 : ℝ)) * thetaFunction) := by
      filter_upwards with y
      simp [Pi.mul_apply, mul_assoc]
    have h' := h.congr_of_eventuallyEq hf
    refine h'.congr_deriv ?_
    ring
  have hterm2 : HasDerivAt
      (fun y : ℝ => - y ^ (5 / 2 : ℝ) * deriv thetaFunction y)
      (- ((5 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * deriv thetaFunction x +
        x ^ (5 / 2 : ℝ) * Fact64IPP.thetaFunction'' x)) x := by
    have h := (hp52.mul hB).neg
    have hf : (fun y : ℝ => - y ^ (5 / 2 : ℝ) * deriv thetaFunction y) =ᶠ[nhds x]
        (-(fun y : ℝ => y ^ (5 / 2 : ℝ) * deriv thetaFunction y)) := by
      filter_upwards with y
      simp [Pi.mul_apply, Pi.neg_apply]
    have h' := h.congr_of_eventuallyEq hf
    refine h'.congr_deriv ?_
    ring
  have hterm3 : HasDerivAt (fun y : ℝ => - (1 / 4) * y ^ (3 / 2 : ℝ))
      (- (1 / 4) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ))) x := by
    have h := hp32.const_mul (-(1 / 4))
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have hR : HasDerivAt
      (fun y : ℝ => - (1 / 2) * y ^ (3 / 2 : ℝ) * thetaFunction y -
        y ^ (5 / 2 : ℝ) * deriv thetaFunction y -
        (1 / 4) * y ^ (3 / 2 : ℝ))
      (- (1 / 2) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * thetaFunction x +
          x ^ (3 / 2 : ℝ) * (∑' n : ℕ, g62' n x)) -
        ((5 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * deriv thetaFunction x +
          x ^ (5 / 2 : ℝ) * Fact64IPP.thetaFunction'' x) -
        (1 / 4) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ))) x := by
    have h := (hterm1.add hterm2).add hterm3
    have hf : (fun y : ℝ => - (1 / 2) * y ^ (3 / 2 : ℝ) * thetaFunction y -
        y ^ (5 / 2 : ℝ) * deriv thetaFunction y -
        (1 / 4) * y ^ (3 / 2 : ℝ)) =ᶠ[nhds x]
        (((fun y : ℝ => - (1 / 2) * y ^ (3 / 2 : ℝ) * thetaFunction y) +
          fun y : ℝ => - y ^ (5 / 2 : ℝ) * deriv thetaFunction y) +
          fun y : ℝ => - (1 / 4) * y ^ (3 / 2 : ℝ)) := by
      filter_upwards with y
      simp only [Pi.add_apply]
      ring
    have h' := h.congr_of_eventuallyEq hf
    refine h'.congr_deriv ?_
    ring
  have hR' : HasDerivAt (fun y : ℝ => deriv thetaFunction (1 / y))
      (- (1 / 2) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * thetaFunction x +
          x ^ (3 / 2 : ℝ) * (∑' n : ℕ, g62' n x)) -
        ((5 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * deriv thetaFunction x +
          x ^ (5 / 2 : ℝ) * Fact64IPP.thetaFunction'' x) -
        (1 / 4) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ))) x := by
    refine hR.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact theta_deriv_inv y hy
  have heq := hcomp.unique hR'
  have hθ_eq : (∑' n : ℕ, g62' n x) = deriv thetaFunction x := hθ0.deriv.symm
  rw [hθ_eq] at heq
  have hcancel : (-(x ^ 2)⁻¹) * (-(x ^ 2)) = 1 := by
    field_simp [hx2]
  have hC : Fact64IPP.thetaFunction'' (1 / x) =
      -x ^ 2 * (- (1 / 2) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * thetaFunction x +
          x ^ (3 / 2 : ℝ) * deriv thetaFunction x) -
        ((5 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * deriv thetaFunction x +
          x ^ (5 / 2 : ℝ) * Fact64IPP.thetaFunction'' x) -
        (1 / 4) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ))) := by
    calc
      Fact64IPP.thetaFunction'' (1 / x)
          = (Fact64IPP.thetaFunction'' (1 / x) * (-(x ^ 2)⁻¹)) * (-(x ^ 2)) := by
            rw [mul_assoc, hcancel, mul_one]
      _ = (- (1 / 2) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * thetaFunction x +
            x ^ (3 / 2 : ℝ) * deriv thetaFunction x) -
          ((5 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * deriv thetaFunction x +
            x ^ (5 / 2 : ℝ) * Fact64IPP.thetaFunction'' x) -
          (1 / 4) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ))) * (-(x ^ 2)) := by
            rw [heq]
      _ = -x ^ 2 * (- (1 / 2) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * thetaFunction x +
            x ^ (3 / 2 : ℝ) * deriv thetaFunction x) -
          ((5 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * deriv thetaFunction x +
            x ^ (5 / 2 : ℝ) * Fact64IPP.thetaFunction'' x) -
          (1 / 4) * ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ))) := by
            ring
  have hdd : deriv (deriv thetaFunction) (1 / x) = Fact64IPP.thetaFunction'' (1 / x) :=
    (Fact62Explicit.hasDerivAt_deriv_thetaFunction (1 / x)
      (one_div_pos.mpr hx)).deriv
  rw [hdd, hC]
  have hx2r : x ^ 2 = x ^ (2 : ℝ) := (Real.rpow_two x).symm
  have h12 : x ^ (2 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  have h12' : x ^ (1 / 2 : ℝ) * x ^ (2 : ℝ) = x ^ (5 / 2 : ℝ) := by
    rw [mul_comm, h12]
  have h32 : x ^ (2 : ℝ) * x ^ (3 / 2 : ℝ) = x ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  have h32' : x ^ (3 / 2 : ℝ) * x ^ (2 : ℝ) = x ^ (7 / 2 : ℝ) := by
    rw [mul_comm, h32]
  have h52 : x ^ (2 : ℝ) * x ^ (5 / 2 : ℝ) = x ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  have h52' : x ^ (5 / 2 : ℝ) * x ^ (2 : ℝ) = x ^ (9 / 2 : ℝ) := by
    rw [mul_comm, h52]
  rw [hx2r]
  ring_nf
  simp only [h12, h12', h32, h32', h52, h52']
  ring

/-- Symétrie du noyau de Riemann : `Φ(-v) = Φ(v)`.
C'est la conséquence des deux équations fonctionnelles dérivées de θ. -/
lemma Phi_neg (v : ℝ) : Phi (-v) = Phi v := by
  set a := Real.exp v with ha_def
  have ha : 0 < a := by rw [ha_def]; exact Real.exp_pos v
  have hx : 0 < a ^ 2 := pow_pos ha 2
  have hexp2v : Real.exp (2 * v) = a ^ 2 := by
    rw [show 2 * v = v * 2 by ring, Real.exp_mul, ← ha_def, Real.rpow_two]
  have h9v : Real.exp ((9 / 2 : ℝ) * v) = a ^ (9 / 2 : ℝ) := by
    rw [show (9 / 2 : ℝ) * v = v * (9 / 2) by ring, Real.exp_mul, ← ha_def]
  have h5v : Real.exp ((5 / 2 : ℝ) * v) = a ^ (5 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) * v = v * (5 / 2) by ring, Real.exp_mul, ← ha_def]
  have hexp2 : Real.exp (2 * -v) = 1 / a ^ 2 := by
    rw [show 2 * -v = -(2 * v) by ring, Real.exp_neg, hexp2v, one_div]
  have h9 : Real.exp ((9 / 2 : ℝ) * -v) = (a ^ (9 / 2 : ℝ))⁻¹ := by
    rw [show (9 / 2 : ℝ) * -v = -((9 / 2 : ℝ) * v) by ring, Real.exp_neg, h9v]
  have h5 : Real.exp ((5 / 2 : ℝ) * -v) = (a ^ (5 / 2 : ℝ))⁻¹ := by
    rw [show (5 / 2 : ℝ) * -v = -((5 / 2 : ℝ) * v) by ring, Real.exp_neg, h5v]
  have hdd_inv : deriv (deriv thetaFunction) (1 / a ^ 2) =
      Fact64IPP.thetaFunction'' (1 / a ^ 2) :=
    (Fact62Explicit.hasDerivAt_deriv_thetaFunction (1 / a ^ 2)
      (one_div_pos.mpr hx)).deriv
  unfold Phi
  rw [hexp2, h9, h5, h9v, h5v, hexp2v]
  rw [← hdd_inv]
  rw [theta_deriv_inv2 (a ^ 2) hx, theta_deriv_inv (a ^ 2) hx]
  have h3 : (a ^ 2) ^ (3 / 2 : ℝ) = a ^ 3 := by
    rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg a), Real.sqrt_sq ha.le]
    norm_num
  have h5' : (a ^ 2) ^ (5 / 2 : ℝ) = a ^ 5 := by
    rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg a), Real.sqrt_sq ha.le]
    norm_num
  have h7 : (a ^ 2) ^ (7 / 2 : ℝ) = a ^ 7 := by
    rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg a), Real.sqrt_sq ha.le]
    norm_num
  have h9' : (a ^ 2) ^ (9 / 2 : ℝ) = a ^ 9 := by
    rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg a), Real.sqrt_sq ha.le]
    norm_num
  rw [h3, h5', h7, h9']
  set s := Real.sqrt a with hs_def
  have hs : 0 < s := by
    rw [hs_def]
    exact Real.sqrt_pos.mpr ha
  have ha_sq : a = s ^ 2 := by
    rw [hs_def]
    exact (Real.sq_sqrt ha.le).symm
  have hs9 : (s ^ 2) ^ (9 / 2 : ℝ) = s ^ 9 := by
    rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg s), Real.sqrt_sq hs.le]
    norm_num
  have hs5 : (s ^ 2) ^ (5 / 2 : ℝ) = s ^ 5 := by
    rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg s), Real.sqrt_sq hs.le]
    norm_num
  rw [ha_sq, hs9, hs5]
  field_simp [hs.ne']
  ring

end Fact62Phi

