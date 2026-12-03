import Mathlib
import RiemannHypothesis.Fact62
import RiemannHypothesis._fact64_ipp
import RiemannHypothesis.XiDiagnostic

open Complex

noncomputable section

namespace Fact62Explicit

/-- Le logarithme complexe d'un réel strictement positif est le logarithme réel.
  `log (x : ℂ) = (Real.log x : ℂ)` pour `x > 0`. -/
lemma fact62_log_of_pos (x : ℝ) (hx : 0 < x) :
    Complex.log (x : ℂ) = (Real.log x : ℂ) := by
  exact (Complex.ofReal_log hx.le).symm

/-- **Cœur du lemme ① (cos-ident).** Pour `x > 0` et `t : ℝ` :
  `x^(i·t/2) + x^(−i·t/2) = 2·cos(½·t·log x)` (où `x^w = exp(w·log x)`). -/
lemma fact62_cos_sum (t : ℝ) (x : ℝ) (hx : 0 < x) :
    (x : ℂ) ^ (Complex.I * ((t : ℂ) / 2)) +
        (x : ℂ) ^ (-(Complex.I * ((t : ℂ) / 2))) =
      2 * (Real.cos (1 / 2 * t * Real.log x) : ℂ) := by
  have hz : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := fact62_log_of_pos x hx
  have harg : (Real.log x : ℂ) * (t : ℂ) / 2 = (1 / 2 * t * Real.log x : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have h1c : (x : ℂ) ^ (Complex.I * ((t : ℂ) / 2))
      = Complex.cos (1 / 2 * t * Real.log x : ℂ) +
        Complex.sin (1 / 2 * t * Real.log x : ℂ) * Complex.I := by
    rw [Complex.cpow_def_of_ne_zero hz]
    rw [hlog]
    rw [show (Real.log x : ℂ) * (Complex.I * ((t : ℂ) / 2)) =
          (1 / 2 * t * Real.log x : ℂ) * Complex.I by
      calc
        (Real.log x : ℂ) * (Complex.I * ((t : ℂ) / 2))
            = (Real.log x : ℂ) * (t : ℂ) / 2 * Complex.I := by ring
        _ = (1 / 2 * t * Real.log x : ℂ) * Complex.I := by rw [harg]]
    rw [Complex.exp_mul_I]
  have harg2 : (Real.log x : ℂ) * (-(Complex.I * ((t : ℂ) / 2))) =
      (-(1 / 2 * t * Real.log x : ℂ)) * Complex.I := by
    calc
      (Real.log x : ℂ) * (-(Complex.I * ((t : ℂ) / 2)))
          = -(((Real.log x : ℂ) * (t : ℂ) / 2) * Complex.I) := by ring
      _ = -((1 / 2 * t * Real.log x : ℂ) * Complex.I) := by rw [harg]
      _ = (-(1 / 2 * t * Real.log x : ℂ)) * Complex.I := by ring
  have h2c : (x : ℂ) ^ (-(Complex.I * ((t : ℂ) / 2)))
      = Complex.cos (1 / 2 * t * Real.log x : ℂ) -
        Complex.sin (1 / 2 * t * Real.log x : ℂ) * Complex.I := by
    rw [Complex.cpow_def_of_ne_zero hz]
    rw [hlog]
    rw [show (Real.log x : ℂ) * (-(Complex.I * ((t : ℂ) / 2))) =
          (-(1 / 2 * t * Real.log x : ℂ)) * Complex.I by exact harg2]
    rw [Complex.exp_mul_I]
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  calc
    (x : ℂ) ^ (Complex.I * ((t : ℂ) / 2)) + (x : ℂ) ^ (-(Complex.I * ((t : ℂ) / 2)))
        = (Complex.cos (1 / 2 * t * Real.log x : ℂ) +
            Complex.sin (1 / 2 * t * Real.log x : ℂ) * Complex.I) +
          (Complex.cos (1 / 2 * t * Real.log x : ℂ) -
            Complex.sin (1 / 2 * t * Real.log x : ℂ) * Complex.I) := by rw [h1c, h2c]
    _ = 2 * Complex.cos (1 / 2 * t * Real.log x : ℂ) := by ring
    _ = 2 * (Real.cos (1 / 2 * t * Real.log x) : ℂ) := by
      simp [Complex.ofReal_cos]

/-- **Lemme ① (cos-ident).** Pour `x > 0` et `s = 1/2 + it`, on a
  `x^(s/2−1) + x^((1−s)/2−1) = 2·x^(−3/4)·cos(½·t·log x)`. -/
lemma fact62_cos_ident (t : ℝ) (x : ℝ) (hx : 0 < x) :
    (x : ℂ) ^ (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2 - 1) +
        (x : ℂ) ^ (((1 : ℂ) - ((1 / 2 : ℂ) + Complex.I * (t : ℂ))) / 2 - 1) =
      2 * (x : ℂ) ^ (-3 / 4 : ℂ) * (Real.cos (1 / 2 * t * Real.log x) : ℂ) := by
  have hz : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
  have hfac1 : (x : ℂ) ^ (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2 - 1)
      = (x : ℂ) ^ (-3 / 4 : ℂ) * (x : ℂ) ^ (Complex.I * ((t : ℂ) / 2)) := by
    have h : (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2 - 1)
        = (-3 / 4 : ℂ) + Complex.I * ((t : ℂ) / 2) := by ring_nf
    rw [h]
    rw [Complex.cpow_add _ _ hz]
  have hfac2 : (x : ℂ) ^ (((1 : ℂ) - ((1 / 2 : ℂ) + Complex.I * (t : ℂ))) / 2 - 1)
      = (x : ℂ) ^ (-3 / 4 : ℂ) * (x : ℂ) ^ (-(Complex.I * ((t : ℂ) / 2))) := by
    have h : (((1 : ℂ) - ((1 / 2 : ℂ) + Complex.I * (t : ℂ))) / 2 - 1)
        = (-3 / 4 : ℂ) + (-(Complex.I * ((t : ℂ) / 2))) := by ring_nf
    rw [h]
    rw [Complex.cpow_add _ _ hz]
  calc
    (x : ℂ) ^ (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2 - 1) +
        (x : ℂ) ^ (((1 : ℂ) - ((1 / 2 : ℂ) + Complex.I * (t : ℂ))) / 2 - 1)
        = ((x : ℂ) ^ (-3 / 4 : ℂ) * (x : ℂ) ^ (Complex.I * ((t : ℂ) / 2))) +
          ((x : ℂ) ^ (-3 / 4 : ℂ) * (x : ℂ) ^ (-(Complex.I * ((t : ℂ) / 2)))) := by rw [hfac1, hfac2]
    _ = (x : ℂ) ^ (-3 / 4 : ℂ) *
          ((x : ℂ) ^ (Complex.I * ((t : ℂ) / 2)) + (x : ℂ) ^ (-(Complex.I * ((t : ℂ) / 2)))) := by ring
    _ = (x : ℂ) ^ (-3 / 4 : ℂ) * (2 * (Real.cos (1 / 2 * t * Real.log x) : ℂ)) := by rw [fact62_cos_sum t x hx]
    _ = 2 * (x : ℂ) ^ (-3 / 4 : ℂ) * (Real.cos (1 / 2 * t * Real.log x) : ℂ) := by ring

/-! ## ② Le cœur de l'IPP double (identité de dérivée + constante de bord) -/

/-- **Antiderivative explicite pour l'IPP double.** Pour `s = 1/2 + it`, on a la relation
`(x^{3/2}θ')'·x^{-1/4}·cos(½t log x) + (1/4+t²)·θ(x)·x^{-3/4}·cos(½t log x) = W'(x)` où
`W(x) = x^{1/4}·[(4xθ'(x)+θ(x))·cos(½t log x) + 2t·θ(x)·sin(½t log x)]`.
C'est l'unique « clé » de l'IPP double (B2+B3) : elle transfère le facteur `s(s−1)` de `θ`
sur `(x^{3/2}θ')'`, et ses valeurs au bord fournissent la constante `+½`. -/
def ippW (t : ℝ) (x : ℝ) : ℝ :=
  x ^ (1 / 4 : ℝ) *
    ((4 * x * deriv thetaFunction x + thetaFunction x) * Real.cos ((1 / 2) * t * Real.log x) +
      2 * t * thetaFunction x * Real.sin ((1 / 2) * t * Real.log x))

/-- **Dérivée `W'`** : le terme `G = (x^{3/2}θ')'·x^{-1/4}·cos(½t log x) − s(s−1)·θ·x^{-3/4}·cos(½t log x)`
avec `s(s−1) = −1/4 − t²`, écrit ici sous la forme `R − L` (les deux membres des deux IPP). -/
def ippG (t : ℝ) (x : ℝ) : ℝ :=
  4 * deriv (fun y : ℝ => y ^ (3 / 2 : ℝ) * deriv thetaFunction y) x / x ^ (1 / 4 : ℝ) *
      Real.cos ((1 / 2) * t * Real.log x) +
    (1 / 4 + t ^ 2) * thetaFunction x / x ^ (3 / 4 : ℝ) * Real.cos ((1 / 2) * t * Real.log x)

/-- **Constante de bord (B4, première moitié).** `W(1) = −4·θ'(1) − θ(1) = −1/2`, conséquence
directe de `fact64_theta_deriv_const` (`−4ψ'(1) − ψ(1) = 1/2`). -/
lemma ippW_one (t : ℝ) : ippW t 1 = -1 / 2 := by
  unfold ippW
  simp [Real.one_rpow, Real.log_one, Real.cos_zero, Real.sin_zero]
  ring_nf
  nlinarith [Fact64IPP.fact64_theta_deriv_const]

/-! ## ③ Dérivées élémentaires pour l'IPP (B2) -/

/-- Dérivée de `x ↦ cos(a·log x)` pour `x > 0`. -/
lemma hasDerivAt_cos_mul_log (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.cos (a * Real.log y))
      (-(a * x⁻¹) * Real.sin (a * Real.log x)) x := by
  have hlog : HasDerivAt Real.log (1 / x) x := by
    simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hx)
  have harg : HasDerivAt (fun y : ℝ => a * Real.log y) (a * x⁻¹) x := by
    simpa [one_div] using hlog.const_mul a
  have h := (Real.hasDerivAt_cos (a * Real.log x)).comp x harg
  convert h using 1
  all_goals first | rfl | ring

/-- Dérivée de `x ↦ sin(a·log x)` pour `x > 0`. -/
lemma hasDerivAt_sin_mul_log (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.sin (a * Real.log y))
      ((a * x⁻¹) * Real.cos (a * Real.log x)) x := by
  have hlog : HasDerivAt Real.log (1 / x) x := by
    simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hx)
  have harg : HasDerivAt (fun y : ℝ => a * Real.log y) (a * x⁻¹) x := by
    simpa [one_div] using hlog.const_mul a
  have h := (Real.hasDerivAt_sin (a * Real.log x)).comp x harg
  convert h using 1
  all_goals first | rfl | ring

/-- `thetaFunction` est dérivable en `x > 0`, de dérivée `deriv thetaFunction x`. -/
lemma hasDerivAt_thetaFunction (x : ℝ) (hx : 0 < x) :
    HasDerivAt thetaFunction (deriv thetaFunction x) x := by
  have h := fact62_thetaFunction_deriv x hx
  rw [h.deriv]
  exact h

/-- `deriv thetaFunction` est dérivable en `x > 0`, de dérivée `thetaFunction'' x`. -/
lemma hasDerivAt_deriv_thetaFunction (x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv thetaFunction) (Fact64IPP.thetaFunction'' x) x := by
  have h := Fact64IPP.fact64_thetaFunction'_deriv x hx
  have hev : deriv thetaFunction =ᶠ[nhds x] Fact64IPP.thetaFunction' := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (Fact64IPP.fact64_thetaFunction'_eq_deriv y hy).symm
  exact h.congr_of_eventuallyEq hev

/-- Dérivée de `x ↦ x^{3/2}·θ'(x)` pour `x > 0`. -/
lemma hasDerivAt_rpow_mul_deriv_thetaFunction (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y ^ (3 / 2 : ℝ) * deriv thetaFunction y)
      ((3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1) * deriv thetaFunction x +
        x ^ (3 / 2 : ℝ) * Fact64IPP.thetaFunction'' x) x := by
  have hp : HasDerivAt (fun y : ℝ => y ^ (3 / 2 : ℝ))
      ((3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  exact hp.mul (hasDerivAt_deriv_thetaFunction x hx)

/-- Forme explicite de `ippG` (après réduction de la dérivée de `x^{3/2}θ'`). -/
lemma ippG_eq_explicit (t x : ℝ) (hx : 0 < x) :
    ippG t x =
      x ^ (1 / 4 : ℝ) *
        ((6 * deriv thetaFunction x + 4 * x * Fact64IPP.thetaFunction'' x +
            (1 / 4 + t ^ 2) * thetaFunction x / x) *
          Real.cos ((1 / 2) * t * Real.log x)) := by
  have hq := hasDerivAt_rpow_mul_deriv_thetaFunction x hx
  rw [ippG, hq.deriv]
  rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num]
  have h12 : x ^ (1 / 2 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by
    rw [show (1 / 2 : ℝ) = (1 / 4 : ℝ) * 2 by norm_num, Real.rpow_mul hx.le]
    norm_num
  have h32 : x ^ (3 / 2 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ (6 : ℕ) := by
    rw [show (3 / 2 : ℝ) = (1 / 4 : ℝ) * 6 by norm_num, Real.rpow_mul hx.le]
    norm_num
  have h34 : x ^ (3 / 4 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ (3 : ℕ) := by
    rw [show (3 / 4 : ℝ) = (1 / 4 : ℝ) * 3 by norm_num, Real.rpow_mul hx.le]
    norm_num
  have hu4 : (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hx.le]
    norm_num
  rw [h12, h32, h34]
  have hu : x ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
  field_simp [hu]
  rw [hu4]
  ring

/-- **B2.** `ippW` est une primitive de `ippG` sur `Ioi 0`. -/
lemma hasDerivAt_ippW (t x : ℝ) (hx : 0 < x) :
    HasDerivAt (ippW t) (ippG t x) x := by
  have hθ := hasDerivAt_thetaFunction x hx
  have hθ' := hasDerivAt_deriv_thetaFunction x hx
  have hp : HasDerivAt (fun y : ℝ => y ^ (1 / 4 : ℝ))
      ((1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hA : HasDerivAt (fun y : ℝ => 4 * y * deriv thetaFunction y + thetaFunction y)
      (4 * deriv thetaFunction x + 4 * x * Fact64IPP.thetaFunction'' x +
        deriv thetaFunction x) x := by
    have h4 : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    exact (h4.mul hθ').add hθ
  have hB : HasDerivAt (fun y : ℝ => 2 * t * thetaFunction y)
      (2 * t * deriv thetaFunction x) x :=
    hθ.const_mul (2 * t)
  have hc : HasDerivAt (fun y : ℝ => Real.cos ((1 / 2) * t * Real.log y))
      (-(((1 / 2) * t) * x⁻¹) * Real.sin ((1 / 2) * t * Real.log x)) x :=
    hasDerivAt_cos_mul_log ((1 / 2) * t) x hx
  have hs : HasDerivAt (fun y : ℝ => Real.sin ((1 / 2) * t * Real.log y))
      ((((1 / 2) * t) * x⁻¹) * Real.cos ((1 / 2) * t * Real.log x)) x :=
    hasDerivAt_sin_mul_log ((1 / 2) * t) x hx
  unfold ippW
  have hinner := (hA.mul hc).add (hB.mul hs)
  have hW := hp.mul hinner
  convert hW using 1
  all_goals first
    | rfl
    | (ext y; rfl)
    | (rw [ippG_eq_explicit t x hx]
       rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num]
       rw [Real.rpow_neg hx.le]
       have h34 : x ^ (3 / 4 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ (3 : ℕ) := by
         rw [show (3 / 4 : ℝ) = (1 / 4 : ℝ) * 3 by norm_num, Real.rpow_mul hx.le]
         norm_num
       rw [h34]
       have hu : x ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx _)
       have hu4 : (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
         rw [← Real.rpow_natCast]
         rw [← Real.rpow_mul hx.le]
         norm_num
       field_simp [hu]
       rw [hu4]
       simp only [Pi.mul_apply, Pi.add_apply]
       ring)

end Fact62Explicit