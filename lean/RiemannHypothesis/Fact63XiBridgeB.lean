/-
# Fact63XiBridgeB.lean — dé-axiomatisation de `Xi_complex_agrees` (copie isolée)

⛔ **Fichier de travail isolé** (créé le 2026-11-30) : il ne remplace rien. Son but est de
mener à terme la preuve de

    Xi_complex_agrees (t : ℝ) : Xi_complex (t : ℂ) = (Xi_function t : ℂ)

hors de `E3Convergence.lean` (où l'énoncé est encore un `axiom`), pour pouvoir ensuite
remplacer l'axiome par un théorème. Il est volontairement **indépendant** de
`Fact62Explicit.lean` (B1 y est re-prouvé ici) afin de ne pas entrer en collision avec les
éditions concurrentes de `Fact63XiBridge.lean`.

## Chaîne de preuve (validée numériquement, cf. `tmp/check_xi_bridge_20261130.py`)

Notations : `ψ = thetaFunction = Σ_{n≥1} e^{−πn²x}`, `c = t/2`, `I = Set.Ioi 1`,
`K = ∫_I ψ(x)·x^{−3/4}·cos(c·log x) dx`.

* **B1** `Λ₀(½+it) = ∫_I 2·ψ(x)·x^{−3/4}·cos(c·log x) dx` (`completedZeta_specialize`) ;
* **B2** décroissance exponentielle de `ψ`, `ψ′`, `ψ″` sur `[1,∞)` (`C·e^{−π(x−1)}`),
  d'où l'intégrabilité de tous les produits utilisés ;
* **B3** dérivées : pour `f = x^{−1/4}cos(c log x)`, `A = x^{3/2}ψ′`,
  `g = ¼cos(c log x) + c·sin(c log x)`, `u = x^{1/4}g` :
  `f′ = −x^{−5/4}g`, `u′ = (c² + 1/16)·x^{−3/4}·cos(c log x)`,
  `A′ = (3/2)x^{1/2}ψ′ + x^{3/2}ψ″` ;
* **B4** deux intégrations par parties sur `I` (`integral_Ioi_of_hasDerivAt_of_tendsto`,
  bords nuls en `+∞`) :
  `∫_I (A·f)′ = −ψ′(1)` donc `∫_I A′f = −ψ′(1) + ∫_I ψ′·u`,
  `∫_I (ψ·u)′ = −ψ(1)/4` donc `∫_I ψ′·u = −ψ(1)/4 − (c² + 1/16)·K` ;
* **B5** conclusion : `4·∫_I A′f = (−4ψ′(1) − ψ(1)) − (4c² + ¼)·K`, et
  `−4ψ′(1) − ψ(1) = 1/2` est exactement `fact64_theta_deriv_const`, d'où
  `4·∫_I A′f = ½ − (4c² + ¼)·K = Xi_complex t` (par B1 et `½·s·(s−1) = −2c² − 1/8`),
  et `Xi_function t = 4·∫_I A′f` par définition.

⚠ `MESURE ≠ PREUVE` (règle 31) : le contrôle numérique corrobore l'énoncé, il ne le démontre pas.
-/
import RiemannHypothesis.E3Convergence
import RiemannHypothesis._fact64_ipp

open scoped BigOperators Real ComplexConjugate
open Complex MeasureTheory

noncomputable section

namespace Fact63B

/-! ## B1. Spécialisation de la forme symétrique en `s = 1/2 + i·t` -/

/-- `exp` de la coercition d'un réel vaut la coercition de l'exponentielle réelle. -/
lemma exp_ofReal (z : ℝ) : Complex.exp (z : ℂ) = (Real.exp z : ℂ) :=
  (Complex.ofReal_exp z).symm

/-- `re((x:ℂ)^u) = x^{Re u}·cos(Im u · log x)` pour `x > 0` réel. -/
lemma cpow_re (x : ℝ) (hx : 0 < x) (u : ℂ) :
    ((x : ℂ) ^ u).re = x ^ (u.re : ℝ) * Real.cos (u.im * Real.log x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hx0le : 0 ≤ x := le_of_lt hx
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := by
    rw [← Complex.ofReal_log hx0le]
  rw [Complex.cpow_def_of_ne_zero hx0, hlog]
  let a : ℝ := u.re
  let b : ℝ := u.im
  have hu : (a : ℂ) + Complex.I * (b : ℂ) = u := by
    apply Complex.ext <;> simp [a, b]
  conv =>
    lhs
    rw [← hu]
  have hdist : (Real.log x : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)) =
      (Real.log x : ℂ) * (a : ℂ) + (Real.log x : ℂ) * (Complex.I * (b : ℂ)) := by
    ring
  calc
    (Complex.exp ((Real.log x : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ)))).re
        = (Complex.exp ((Real.log x : ℂ) * (a : ℂ) +
            (Real.log x : ℂ) * (Complex.I * (b : ℂ)))).re := by rw [hdist]
    _ = (Complex.exp ((Real.log x : ℂ) * (a : ℂ)) *
          Complex.exp ((Real.log x : ℂ) * (Complex.I * (b : ℂ)))).re := by
          rw [Complex.exp_add]
    _ = x ^ a * Real.cos (b * Real.log x) := by
          have hf1 : Complex.exp ((Real.log x : ℂ) * (a : ℂ)) = ((x ^ a : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]
            rw [exp_ofReal]
            congr 1
            rw [Real.rpow_def_of_pos hx a]
          have hcomb : (Real.log x : ℂ) * (Complex.I * (b : ℂ)) =
              ((b * Real.log x : ℝ) : ℂ) * Complex.I := by
            rw [Complex.ofReal_mul]
            ring
          rw [hf1]
          rw [Complex.mul_re]
          have hre1 : (↑(x ^ a : ℝ) : ℂ).re = x ^ a := by simp
          have him1 : (↑(x ^ a : ℝ) : ℂ).im = 0 := by simp
          rw [hre1, him1]
          simp only [sub_zero, zero_mul]
          rw [hcomb]
          rw [Complex.exp_ofReal_mul_I_re (b * Real.log x)]
    _ = x ^ (u.re : ℝ) * Real.cos (u.im * Real.log x) := by
          rw [show a = u.re by rfl, show b = u.im by rfl]

/-- Pour `x > 0` réel et `u : ℂ` : `x^u + x^conj(u) = 2·x^{Re u}·cos(Im u · log x)` (réel). -/
lemma cpow_add_conj (x : ℝ) (hx : 0 < x) (u : ℂ) :
    (x : ℂ) ^ u + (x : ℂ) ^ (conj u) =
      Complex.ofReal (2 * x ^ (u.re : ℝ) * Real.cos (u.im * Real.log x)) := by
  have hx0le : 0 ≤ x := le_of_lt hx
  have harg : (x : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hx0le]
    exact ne_of_lt Real.pi_pos
  rw [Complex.cpow_conj (x : ℂ) u harg]
  rw [Complex.conj_ofReal]
  rw [Complex.add_conj]
  rw [cpow_re x hx u]
  congr 1
  ring

/-- **B1.** `Λ₀(1/2 + i·t) = ∫_I 2·ψ(x)·x^{−3/4}·cos(½·t·log x) dx` (intégrale complexe
d'un intégrande réel). -/
theorem completedZeta_specialize (t : ℝ) :
    completedRiemannZeta₀ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
      ∫ x in Set.Ioi 1,
        Complex.ofReal ((2 : ℝ) * thetaFunction x * (x : ℝ) ^ (-3 / 4 : ℝ) *
          Real.cos ((1 / 2 : ℝ) * t * Real.log x)) := by
  let s : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ)
  rw [fact62_completedRiemannZeta₀_symm s]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : 0 < x := lt_trans zero_lt_one (Set.mem_Ioi.mp hx)
  let u : ℂ := s / 2 - 1
  have hu_eq : u = (-3 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [u, s]
    push_cast
    ring
  have hu_re : u.re = -3 / 4 := by
    rw [hu_eq]
    simp
  have hu_im : u.im = t / 2 := by
    rw [hu_eq]
    simp
  have hu_conj : (1 - s) / 2 - 1 = conj u := by
    rw [hu_eq]
    dsimp [s]
    simp only [map_add, map_mul, map_div₀, map_neg, Complex.conj_ofNat,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  calc
    ((thetaFunction x : ℂ) *
        ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)))
        = (thetaFunction x : ℂ) * ((x : ℂ) ^ u + (x : ℂ) ^ (conj u)) := by
          congr 1
          rw [hu_conj]
    _ = (thetaFunction x : ℂ) *
          Complex.ofReal (2 * x ^ (u.re : ℝ) * Real.cos (u.im * Real.log x)) := by
          rw [cpow_add_conj x hx0 u]
    _ = Complex.ofReal
          (2 * thetaFunction x * x ^ (u.re : ℝ) * Real.cos (u.im * Real.log x)) := by
          rw [← Complex.ofReal_mul]
          congr 1
          ring
    _ = Complex.ofReal
          (2 * thetaFunction x * (x : ℝ) ^ (-3 / 4 : ℝ) *
            Real.cos ((1 / 2 : ℝ) * t * Real.log x)) := by
          have harg : u.im * Real.log x = (1 / 2 : ℝ) * t * Real.log x := by
            rw [hu_im]
            ring
          rw [hu_re, harg]

/-! ## B2. Décroissance exponentielle de `ψ`, `ψ′`, `ψ″` sur `[1, ∞)` -/

section Bounds

/-- Sommabilité de la série `g62` (termes de `ψ = thetaFunction`) pour `y > 0`. -/
lemma summable_g62 (y : ℝ) (hy : 0 < y) : Summable (fun n : ℕ => g62 n y) := by
  refine (summable_nat_add_iff (f := fun n : ℕ => g62 n y) 1).mp ?_
  refine Summable.congr (fact62_summable_theta_shift y hy) (fun n => ?_)
  simp only [g62]
  rw [ite_eq_right (Nat.succ_ne_zero n)]
  congr 1
  push_cast
  ring

/-- Sommabilité de la série dérivée `g62'` (termes de `ψ′`) pour `y > 0`. -/
lemma summable_g62' (y : ℝ) (hy : 0 < y) : Summable (fun n : ℕ => g62' n y) := by
  refine Summable.congr (fact62_summable_theta_deriv y hy).neg (fun n => ?_)
  by_cases hn : n = 0
  · subst hn
    simp [g62']
  · simp only [g62', ite_eq_right hn]
    ring_nf

/-- Sommabilité de la série dérivée seconde `g62''` (termes de `ψ″`) pour `y > 0`. -/
lemma summable_g62'' (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => Fact64IPP.g62'' n y) := by
  refine Summable.congr (Fact64IPP.fact64_summable_theta_second_deriv y hy) (fun n => ?_)
  by_cases hn : n = 0
  · subst hn
    simp [Fact64IPP.g62'']
  · simp only [Fact64IPP.g62'', ite_eq_right hn]
    ring_nf

/-- **Marche de décroissance.** Pour `n ≥ 1` et `x ≥ 1` :
`e^{−n²πx} ≤ e^{−n²π}·e^{−π(x−1)}`. -/
lemma exp_decay_step (n : ℕ) (hn : n ≠ 0) (x : ℝ) (hx : 1 ≤ x) :
    Real.exp (-((n : ℝ) ^ 2) * π * x) ≤
      Real.exp (-((n : ℝ) ^ 2) * π) * Real.exp (-(π * (x - 1))) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    nlinarith
  have key : 0 ≤ π * ((n : ℝ) ^ 2 - 1) * (x - 1) :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by linarith)
  nlinarith [key]

/-- **Majorant de `ψ`** : `ψ(x) ≤ ψ(1)·e^{−π(x−1)}` pour `x ≥ 1`. -/
lemma thetaFunction_le (x : ℝ) (hx : 1 ≤ x) :
    thetaFunction x ≤ thetaFunction 1 * Real.exp (-(π * (x - 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsum1 : Summable (fun n : ℕ => g62 n 1 * Real.exp (-(π * (x - 1)))) :=
    (summable_g62 1 zero_lt_one).mul_right _
  have hle : ∀ n : ℕ, g62 n x ≤ g62 n 1 * Real.exp (-(π * (x - 1))) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [g62]
    · simp only [g62, ite_eq_right hn]
      simpa using exp_decay_step n hn x hx
  calc thetaFunction x = ∑' n : ℕ, g62 n x := rfl
    _ ≤ ∑' n : ℕ, g62 n 1 * Real.exp (-(π * (x - 1))) :=
        (summable_g62 x hx0).tsum_le_tsum hle hsum1
    _ = (∑' n : ℕ, g62 n 1) * Real.exp (-(π * (x - 1))) := tsum_mul_right
    _ = thetaFunction 1 * Real.exp (-(π * (x - 1))) := by
        rw [show (∑' n : ℕ, g62 n 1) = thetaFunction 1 from rfl]

/-- **Majorant de `ψ′`** : `|ψ′(x)| ≤ (−ψ′(1))·e^{−π(x−1)}` pour `x ≥ 1`. -/
lemma abs_deriv_theta_le (x : ℝ) (hx : 1 ≤ x) :
    |deriv thetaFunction x| ≤ (-deriv thetaFunction 1) * Real.exp (-(π * (x - 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set E : ℝ := Real.exp (-(π * (x - 1))) with hE
  have hderiv1 : deriv thetaFunction 1 = ∑' n : ℕ, g62' n 1 :=
    fact62_thetaFunction_deriv_eq 1 zero_lt_one
  have hnorm : Summable (fun n : ℕ => ‖g62' n x‖) := by
    have h := (summable_g62' x hx0).abs
    simpa only [Real.norm_eq_abs] using h
  have hmaj : Summable (fun n : ℕ => (-g62' n 1) * E) :=
    (summable_g62' 1 zero_lt_one).neg.mul_right E
  have hpoint : ∀ n : ℕ, ‖g62' n x‖ ≤ (-g62' n 1) * E := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [g62']
    · have hnp : 0 ≤ ((n : ℝ) ^ 2) * π := by positivity
      have hstep := exp_decay_step n hn x hx
      have hxl : g62' n x = -(((n : ℝ) ^ 2) * π * Real.exp (-((n : ℝ) ^ 2) * π * x)) := by
        simp only [g62', ite_eq_right hn]
        ring
      have hx1 : g62' n 1 = -(((n : ℝ) ^ 2) * π * Real.exp (-((n : ℝ) ^ 2) * π * 1)) := by
        simp only [g62', ite_eq_right hn]
        ring
      rw [hxl, hx1, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      calc ((n : ℝ) ^ 2) * π * Real.exp (-((n : ℝ) ^ 2) * π * x)
          ≤ ((n : ℝ) ^ 2) * π * (Real.exp (-((n : ℝ) ^ 2) * π) * E) :=
            mul_le_mul_of_nonneg_left hstep hnp
        _ = (- -(((n : ℝ) ^ 2) * π * Real.exp (-((n : ℝ) ^ 2) * π * 1))) * E := by
            ring
  calc |deriv thetaFunction x| = |∑' n : ℕ, g62' n x| := by
        rw [fact62_thetaFunction_deriv_eq x hx0]
        rfl
    _ = ‖∑' n : ℕ, g62' n x‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖g62' n x‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (-g62' n 1) * E := hnorm.tsum_le_tsum hpoint hmaj
    _ = (∑' n : ℕ, -g62' n 1) * E := tsum_mul_right
    _ = (-deriv thetaFunction 1) * E := by
        rw [tsum_neg, hderiv1]

/-- **Majorant de `ψ″`** : `|ψ″(x)| ≤ ψ″(1)·e^{−π(x−1)}` pour `x ≥ 1`
(`ψ″` est à termes positifs, donc sa propre valeur en `1` majore). -/
lemma abs_thetaFunction''_le (x : ℝ) (hx : 1 ≤ x) :
    |Fact64IPP.thetaFunction'' x| ≤
      Fact64IPP.thetaFunction'' 1 * Real.exp (-(π * (x - 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set E : ℝ := Real.exp (-(π * (x - 1))) with hE
  have hnorm : Summable (fun n : ℕ => ‖Fact64IPP.g62'' n x‖) := by
    have h := (summable_g62'' x hx0).abs
    simpa only [Real.norm_eq_abs] using h
  have hmaj : Summable (fun n : ℕ => Fact64IPP.g62'' n 1 * E) :=
    (summable_g62'' 1 zero_lt_one).mul_right E
  have hpoint : ∀ n : ℕ, ‖Fact64IPP.g62'' n x‖ ≤ Fact64IPP.g62'' n 1 * E := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [Fact64IPP.g62'']
    · have hnp : 0 ≤ ((n : ℝ) ^ 2 * π) ^ 2 := by positivity
      have hstep := exp_decay_step n hn x hx
      have hxl : Fact64IPP.g62'' n x =
          ((n : ℝ) ^ 2 * π) ^ 2 * Real.exp (-((n : ℝ) ^ 2) * π * x) := by
        simp only [Fact64IPP.g62'', ite_eq_right hn]
      have hx1 : Fact64IPP.g62'' n 1 =
          ((n : ℝ) ^ 2 * π) ^ 2 * Real.exp (-((n : ℝ) ^ 2) * π) := by
        simp only [Fact64IPP.g62'', ite_eq_right hn]
        rw [mul_one]
      rw [hxl, hx1, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ((n : ℝ) ^ 2 * π) ^ 2 * Real.exp (-((n : ℝ) ^ 2) * π * x)
          ≤ ((n : ℝ) ^ 2 * π) ^ 2 * (Real.exp (-((n : ℝ) ^ 2) * π) * E) :=
            mul_le_mul_of_nonneg_left hstep hnp
        _ = ((n : ℝ) ^ 2 * π) ^ 2 * Real.exp (-((n : ℝ) ^ 2) * π) * E := by
            ring
  calc |Fact64IPP.thetaFunction'' x| = ‖∑' n : ℕ, Fact64IPP.g62'' n x‖ := by
        rw [Real.norm_eq_abs]
        rfl
    _ ≤ ∑' n : ℕ, ‖Fact64IPP.g62'' n x‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, Fact64IPP.g62'' n 1 * E := hnorm.tsum_le_tsum hpoint hmaj
    _ = (∑' n : ℕ, Fact64IPP.g62'' n 1) * E := tsum_mul_right
    _ = Fact64IPP.thetaFunction'' 1 * E := rfl

end Bounds

/-! ## B3. Dérivées des briques `f`, `g`, `u` -/

section Derivatives

/-- `f(x) = x^{−1/4}·cos(c·log x)` avec `c = t/2`. -/
def fcr (t : ℝ) (x : ℝ) : ℝ :=
  x ^ (-1 / 4 : ℝ) * Real.cos (t / 2 * Real.log x)

/-- `g(x) = ¼·cos(c·log x) + c·sin(c·log x)` avec `c = t/2`. -/
def gcr (t : ℝ) (x : ℝ) : ℝ :=
  1 / 4 * Real.cos (t / 2 * Real.log x) + (t / 2) * Real.sin (t / 2 * Real.log x)

/-- `u(x) = x^{1/4}·g(x)`. -/
def ucr (t : ℝ) (x : ℝ) : ℝ :=
  x ^ (1 / 4 : ℝ) * gcr t x

/-- Dérivée brute de `f` (produit `x^{−1/4} · cos(c log x)`). -/
lemma hasDerivAt_fcr_raw (t x : ℝ) (hx : 0 < x) :
    HasDerivAt (fcr t)
      (-1 / 4 * x ^ (-1 / 4 - 1 : ℝ) * Real.cos (t / 2 * Real.log x) +
        x ^ (-1 / 4 : ℝ) * (-Real.sin (t / 2 * Real.log x) * (t / 2 * x⁻¹))) x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have h1 : HasDerivAt (fun y : ℝ => y ^ (-1 / 4 : ℝ)) (-1 / 4 * x ^ (-1 / 4 - 1 : ℝ)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hxne)
  have hmul : HasDerivAt (fun y : ℝ => t / 2 * Real.log y) (t / 2 * x⁻¹) x :=
    (Real.hasDerivAt_log hxne).const_mul (t / 2)
  have h2 : HasDerivAt (fun y : ℝ => Real.cos (t / 2 * Real.log y))
      (-Real.sin (t / 2 * Real.log x) * (t / 2 * x⁻¹)) x := hmul.cos
  have h := h1.mul h2
  change HasDerivAt (fun y : ℝ => y ^ (-1 / 4 : ℝ) * Real.cos (t / 2 * Real.log y)) _ x at h ⊢
  exact h

/-- **`f′ = −x^{−5/4}·g`** (forme utilisée dans l'IPP). -/
lemma fcr_deriv_val (t x : ℝ) (hx : 0 < x) :
    (-1 / 4 * x ^ (-1 / 4 - 1 : ℝ) * Real.cos (t / 2 * Real.log x) +
        x ^ (-1 / 4 : ℝ) * (-Real.sin (t / 2 * Real.log x) * (t / 2 * x⁻¹)))
      = -(x ^ (-5 / 4 : ℝ)) * gcr t x := by
  have hxinv : x⁻¹ = x ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  have hp : (-1 / 4 - 1 : ℝ) = -5 / 4 := by norm_num
  have hcomb : x ^ (-1 / 4 : ℝ) * x ^ (-1 : ℝ) = x ^ (-5 / 4 : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  rw [hxinv, hp]
  simp only [gcr]
  calc -1 / 4 * x ^ (-5 / 4 : ℝ) * Real.cos (t / 2 * Real.log x) +
        x ^ (-1 / 4 : ℝ) * (-Real.sin (t / 2 * Real.log x) * (t / 2 * x ^ (-1 : ℝ)))
      = -1 / 4 * x ^ (-5 / 4 : ℝ) * Real.cos (t / 2 * Real.log x) +
          (-(t / 2)) * (x ^ (-1 / 4 : ℝ) * x ^ (-1 : ℝ)) * Real.sin (t / 2 * Real.log x) := by
          ring
    _ = -1 / 4 * x ^ (-5 / 4 : ℝ) * Real.cos (t / 2 * Real.log x) +
          (-(t / 2)) * x ^ (-5 / 4 : ℝ) * Real.sin (t / 2 * Real.log x) := by rw [hcomb]
    _ = -(x ^ (-5 / 4 : ℝ)) *
          (1 / 4 * Real.cos (t / 2 * Real.log x) + (t / 2) * Real.sin (t / 2 * Real.log x)) := by
          ring

/-- Dérivée brute de `u = x^{1/4}·g`. -/
lemma hasDerivAt_ucr_raw (t x : ℝ) (hx : 0 < x) :
    HasDerivAt (ucr t)
      (1 / 4 * x ^ (1 / 4 - 1 : ℝ) * gcr t x +
        x ^ (1 / 4 : ℝ) * (1 / 4 * (-Real.sin (t / 2 * Real.log x) * (t / 2 * x⁻¹)) +
          (t / 2) * (Real.cos (t / 2 * Real.log x) * (t / 2 * x⁻¹)))) x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have h1 : HasDerivAt (fun y : ℝ => y ^ (1 / 4 : ℝ)) (1 / 4 * x ^ (1 / 4 - 1 : ℝ)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hxne)
  have hmul : HasDerivAt (fun y : ℝ => t / 2 * Real.log y) (t / 2 * x⁻¹) x :=
    (Real.hasDerivAt_log hxne).const_mul (t / 2)
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (t / 2 * Real.log y))
      (-Real.sin (t / 2 * Real.log x) * (t / 2 * x⁻¹)) x := hmul.cos
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (t / 2 * Real.log y))
      (Real.cos (t / 2 * Real.log x) * (t / 2 * x⁻¹)) x := hmul.sin
  have hg : HasDerivAt (gcr t)
      (1 / 4 * (-Real.sin (t / 2 * Real.log x) * (t / 2 * x⁻¹)) +
        (t / 2) * (Real.cos (t / 2 * Real.log x) * (t / 2 * x⁻¹))) x := by
    have hsum := (hcos.const_mul (1 / 4)).add (hsin.const_mul (t / 2))
    change HasDerivAt
      (fun y : ℝ => 1 / 4 * Real.cos (t / 2 * Real.log y) +
        (t / 2) * Real.sin (t / 2 * Real.log y)) _ x at hsum ⊢
    exact hsum
  have h := h1.mul hg
  change HasDerivAt
    (fun y : ℝ => y ^ (1 / 4 : ℝ) *
      (1 / 4 * Real.cos (t / 2 * Real.log y) +
        (t / 2) * Real.sin (t / 2 * Real.log y))) _ x at h ⊢
  exact h

/-- **`u′ = (c² + 1/16)·x^{−3/4}·cos(c log x)`** (forme utilisée dans l'IPP). -/
lemma ucr_deriv_val (t x : ℝ) (hx : 0 < x) :
    (1 / 4 * x ^ (1 / 4 - 1 : ℝ) * gcr t x +
        x ^ (1 / 4 : ℝ) * (1 / 4 * (-Real.sin (t / 2 * Real.log x) * (t / 2 * x⁻¹)) +
          (t / 2) * (Real.cos (t / 2 * Real.log x) * (t / 2 * x⁻¹))))
      = ((t / 2) ^ 2 + 1 / 16) * x ^ (-3 / 4 : ℝ) * Real.cos (t / 2 * Real.log x) := by
  have hxinv : x⁻¹ = x ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  have hp : (1 / 4 - 1 : ℝ) = -3 / 4 := by norm_num
  have hcomb : x ^ (1 / 4 : ℝ) * x ^ (-1 : ℝ) = x ^ (-3 / 4 : ℝ) := by
    rw [← Real.rpow_add hx]
    norm_num
  rw [hxinv, hp]
  simp only [gcr]
  calc 1 / 4 * x ^ (-3 / 4 : ℝ) *
          (1 / 4 * Real.cos (t / 2 * Real.log x) + (t / 2) * Real.sin (t / 2 * Real.log x)) +
        x ^ (1 / 4 : ℝ) *
          (1 / 4 * (-Real.sin (t / 2 * Real.log x) * (t / 2 * x ^ (-1 : ℝ))) +
            (t / 2) * (Real.cos (t / 2 * Real.log x) * (t / 2 * x ^ (-1 : ℝ))))
      = 1 / 16 * x ^ (-3 / 4 : ℝ) * Real.cos (t / 2 * Real.log x) +
          (t / 8) * x ^ (-3 / 4 : ℝ) * Real.sin (t / 2 * Real.log x) +
          (-(t / 8)) * (x ^ (1 / 4 : ℝ) * x ^ (-1 : ℝ)) * Real.sin (t / 2 * Real.log x) +
          (t ^ 2 / 4) * (x ^ (1 / 4 : ℝ) * x ^ (-1 : ℝ)) * Real.cos (t / 2 * Real.log x) := by
          ring
    _ = ((t / 2) ^ 2 + 1 / 16) * x ^ (-3 / 4 : ℝ) * Real.cos (t / 2 * Real.log x) := by
          rw [hcomb]
          ring

/-- `A(x) = x^{3/2}·ψ′(x)` (avec `ψ′ = Fact64IPP.thetaFunction'`). -/
def Acr (x : ℝ) : ℝ :=
  x ^ (3 / 2 : ℝ) * Fact64IPP.thetaFunction' x

/-- **`A′ = (3/2)x^{1/2}ψ′ + x^{3/2}ψ″`**. -/
lemma hasDerivAt_Acr (x : ℝ) (hx : 0 < x) :
    HasDerivAt Acr ((3 / 2) * x ^ (1 / 2 : ℝ) * Fact64IPP.thetaFunction' x +
      x ^ (3 / 2 : ℝ) * Fact64IPP.thetaFunction'' x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ (3 / 2 : ℝ)) (3 / 2 * x ^ (3 / 2 - 1 : ℝ)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have h2 : HasDerivAt Fact64IPP.thetaFunction' (Fact64IPP.thetaFunction'' x) x :=
    Fact64IPP.fact64_thetaFunction'_deriv x hx
  have h := h1.mul h2
  change HasDerivAt
    (fun y : ℝ => y ^ (3 / 2 : ℝ) * Fact64IPP.thetaFunction' y) _ x at h ⊢
  refine h.congr_deriv ?_
  have hp : (3 / 2 - 1 : ℝ) = 1 / 2 := by norm_num
  rw [hp]

end Derivatives

/-! ## B4. Intégrabilité sur `I = Set.Ioi 1` -/

section Integrability

/-- Réécriture du décalage exponentiel : `e^{−π(x−1)} = e^π·e^{−πx}`. -/
lemma exp_shift (x : ℝ) :
    Real.exp (-(π * (x - 1))) = Real.exp π * Real.exp (-π * x) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- `ψ ≥ 0` (série à termes positifs). -/
lemma thetaFunction_nonneg (x : ℝ) : 0 ≤ thetaFunction x :=
  tsum_nonneg fun n => by
    by_cases hn : n = 0
    · subst hn
      simp [g62]
    · simp only [g62, ite_eq_right hn]
      positivity

/-- `|ψ(x)| ≤ ψ(1)·e^{−π(x−1)}` pour `x ≥ 1`. -/
lemma abs_thetaFunction_le (x : ℝ) (hx : 1 ≤ x) :
    |thetaFunction x| ≤ thetaFunction 1 * Real.exp (-(π * (x - 1))) := by
  rw [abs_of_nonneg (thetaFunction_nonneg x)]
  exact thetaFunction_le x hx

/-- `|ψ′(x)| ≤ (−ψ′(1))·e^{−π(x−1)}` pour `x ≥ 1`. -/
lemma abs_thetaFunction'_le (x : ℝ) (hx : 1 ≤ x) :
    |Fact64IPP.thetaFunction' x| ≤
      (-deriv thetaFunction 1) * Real.exp (-(π * (x - 1))) := by
  rw [Fact64IPP.fact64_thetaFunction'_eq_deriv x (lt_of_lt_of_le zero_lt_one hx)]
  exact abs_deriv_theta_le x hx

/-- `ψ` est continue sur `Ioi 0`. -/
lemma continuousOn_thetaFunction : ContinuousOn thetaFunction (Set.Ioi 0) :=
  fun x hx => (fact62_thetaFunction_deriv x hx).continuousAt.continuousWithinAt

/-- `ψ′` est continue sur `Ioi 0`. -/
lemma continuousOn_thetaFunction' : ContinuousOn Fact64IPP.thetaFunction' (Set.Ioi 0) :=
  fun x hx => (Fact64IPP.fact64_thetaFunction'_deriv x hx).continuousAt.continuousWithinAt

/-- `ψ″` est continue sur `Ioi 0` (somme localement dominée de fonctions continues). -/
lemma continuousOn_thetaFunction'' : ContinuousOn Fact64IPP.thetaFunction'' (Set.Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  have hx2 : 0 < x / 2 := by linarith
  have hu : Summable (fun n : ℕ => π ^ 2 * (n : ℝ) ^ 4 * Real.exp (-π * (n : ℝ) ^ 2 * (x / 2))) := by
    refine (Fact64IPP.fact64_summable_theta_second_deriv (x / 2) hx2).congr (fun n => ?_)
    rw [show ((n : ℝ) ^ 2 * π) ^ 2 = π ^ 2 * (n : ℝ) ^ 4 by ring]
  have hf : ∀ n : ℕ, ContinuousOn (fun y : ℝ => Fact64IPP.g62'' n y) (Set.Ioi (x / 2)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [Fact64IPP.g62'']
      exact continuousOn_const
    · simp only [Fact64IPP.g62'', ite_eq_right hn]
      fun_prop
  have hfu : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioi (x / 2) →
      ‖Fact64IPP.g62'' n y‖ ≤ π ^ 2 * (n : ℝ) ^ 4 * Real.exp (-π * (n : ℝ) ^ 2 * (x / 2)) :=
    fun n y hy => Fact64IPP.fact64_g62''_bound x n y hy
  have hcont := continuousOn_tsum hf hu hfu
  exact (hcont.continuousAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (half_lt_self hx0)))).continuousWithinAt

/-- Continuité de `x ↦ x^s` sur `Ioi 1`. -/
lemma continuousOn_rpow_const (s : ℝ) :
    ContinuousOn (fun x : ℝ => x ^ s) (Set.Ioi 1) :=
  fun x hx =>
    (Real.continuousAt_rpow_const x s
      (Or.inl (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hx))))).continuousWithinAt

/-- Continuité de `x ↦ cos(c·log x)` sur `Ioi 1`. -/
lemma continuousOn_cos_log (c : ℝ) :
    ContinuousOn (fun x : ℝ => Real.cos (c * Real.log x)) (Set.Ioi 1) := by
  refine Real.continuous_cos.comp_continuousOn ?_
  refine (continuousOn_const.mul (Real.continuousOn_log.mono ?_))
  intro x hx
  exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)))

/-- `|g(x)| ≤ 1/4 + |t|/2`. -/
lemma abs_gcr_le (t : ℝ) (x : ℝ) : |gcr t x| ≤ 1 / 4 + |t| / 2 := by
  have h1 : |(1 / 4 : ℝ) * Real.cos (t / 2 * Real.log x)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    nlinarith [Real.abs_cos_le_one (t / 2 * Real.log x), abs_nonneg (Real.cos (t / 2 * Real.log x))]
  have h2 : |(t / 2) * Real.sin (t / 2 * Real.log x)| ≤ |t| / 2 := by
    rw [abs_mul, show |t / 2| = |t| / 2 by rw [abs_div]; norm_num]
    calc |t| / 2 * |Real.sin (t / 2 * Real.log x)| ≤ |t| / 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = |t| / 2 := mul_one _
  calc |gcr t x| = |(1 / 4 : ℝ) * Real.cos (t / 2 * Real.log x) +
        (t / 2) * Real.sin (t / 2 * Real.log x)| := rfl
    _ ≤ |(1 / 4 : ℝ) * Real.cos (t / 2 * Real.log x)| +
        |(t / 2) * Real.sin (t / 2 * Real.log x)| := abs_add_le _ _
    _ ≤ 1 / 4 + |t| / 2 := add_le_add h1 h2

/-- `|f(x)| ≤ x^{−1/4}`. -/
lemma abs_fcr_le (t : ℝ) (x : ℝ) (hx : 0 ≤ x) : |fcr t x| ≤ x ^ (-1 / 4 : ℝ) := by
  have hp : (0 : ℝ) ≤ x ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hx _
  rw [fcr, abs_mul, abs_of_nonneg hp]
  calc x ^ (-1 / 4 : ℝ) * |Real.cos (t / 2 * Real.log x)| ≤ x ^ (-1 / 4 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hp
    _ = x ^ (-1 / 4 : ℝ) := mul_one _

/-- `|u(x)| ≤ x^{1/4}·(1/4 + |t|/2)`. -/
lemma abs_ucr_le (t : ℝ) (x : ℝ) (hx : 0 ≤ x) :
    |ucr t x| ≤ x ^ (1 / 4 : ℝ) * (1 / 4 + |t| / 2) := by
  have hp : (0 : ℝ) ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx _
  rw [ucr, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (abs_gcr_le t x) hp

/-- `x ↦ x^s·e^{−πx}` est intégrable sur `Ioi 1` pour `s > −1`. -/
lemma integrableOn_rpow_mul_exp_neg (s : ℝ) (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-π * x)) (Set.Ioi 1) := by
  have h0 : IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-π * x ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s) (b := π) hs one_pos Real.pi_pos
  have h1 : IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-π * x)) (Set.Ioi 0) := by
    simpa using h0
  exact h1.mono_set (by intro x hx; exact Set.mem_Ioi.mpr (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)))

/-- **Critère d'intégrabilité** : continue sur `Ioi 1` et dominée par `C·x^s·e^{−πx}`. -/
lemma integrableOn_of_continuousOn_le {f : ℝ → ℝ} {s C : ℝ} (hs : -1 < s)
    (hcont : ContinuousOn f (Set.Ioi 1))
    (hbound : ∀ x ∈ Set.Ioi 1, ‖f x‖ ≤ C * (x ^ s * Real.exp (-π * x))) :
    IntegrableOn f (Set.Ioi 1) :=
  ((integrableOn_rpow_mul_exp_neg s hs).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hbound x hx)

/-- Noyau de la représentation intégrale :
`k(x) = ψ(x)·x^{−3/4}·cos(c·log x)`, `c = t/2`. -/
def kcr (t : ℝ) (x : ℝ) : ℝ :=
  thetaFunction x * x ^ (-3 / 4 : ℝ) * Real.cos (t / 2 * Real.log x)

/-! ### B4.1. Continuité des briques sur `Ioi 1` -/

/-- Continuité de `x ↦ sin(c·log x)` sur `Ioi 1`. -/
lemma continuousOn_sin_log (c : ℝ) :
    ContinuousOn (fun x : ℝ => Real.sin (c * Real.log x)) (Set.Ioi 1) := by
  refine Real.continuous_sin.comp_continuousOn ?_
  refine (continuousOn_const.mul (Real.continuousOn_log.mono ?_))
  intro x hx
  exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hx)))

lemma continuousOn_gcr (t : ℝ) : ContinuousOn (gcr t) (Set.Ioi 1) :=
  ((continuousOn_cos_log (t / 2)).const_mul (1 / 4)).add
    ((continuousOn_sin_log (t / 2)).const_mul (t / 2))

lemma continuousOn_fcr (t : ℝ) : ContinuousOn (fcr t) (Set.Ioi 1) :=
  (continuousOn_rpow_const (-1 / 4)).mul (continuousOn_cos_log (t / 2))

lemma continuousOn_ucr (t : ℝ) : ContinuousOn (ucr t) (Set.Ioi 1) :=
  (continuousOn_rpow_const (1 / 4)).mul (continuousOn_gcr t)

lemma continuousOn_Acr : ContinuousOn Acr (Set.Ioi 1) :=
  (continuousOn_rpow_const (3 / 2)).mul
    (continuousOn_thetaFunction'.mono
    (fun x hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one hx)))

lemma continuousOn_thetaFunction_one : ContinuousOn thetaFunction (Set.Ioi 1) :=
  continuousOn_thetaFunction.mono (fun x hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one hx))

lemma continuousOn_thetaFunction'_one : ContinuousOn Fact64IPP.thetaFunction' (Set.Ioi 1) :=
  continuousOn_thetaFunction'.mono (fun x hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one hx))

lemma continuousOn_thetaFunction''_one : ContinuousOn Fact64IPP.thetaFunction'' (Set.Ioi 1) :=
  continuousOn_thetaFunction''.mono (fun x hx => Set.mem_Ioi.mpr (lt_trans zero_lt_one hx))

/-- `x^a·x^b = x^{a+b}` pour `x > 0`. -/
lemma rpow_mul_rpow (x : ℝ) (hx : 0 < x) (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) :=
  (Real.rpow_add hx a b).symm

/-! ### B4.2. Les cinq intégrabilités -/

/-- `ψ(x)·x^{−3/4}·cos(c log x)` est intégrable sur `Ioi 1`. -/
lemma integrableOn_kcr (t : ℝ) : IntegrableOn (kcr t) (Set.Ioi 1) := by
  refine integrableOn_of_continuousOn_le (s := -3 / 4) (C := thetaFunction 1 * Real.exp π)
    (by norm_num) ?_ ?_
  · exact (continuousOn_thetaFunction_one.mul (continuousOn_rpow_const (-3 / 4))).mul
      (continuousOn_cos_log (t / 2))
  · intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hp : (0 : ℝ) ≤ x ^ (-3 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
    have hψ := abs_thetaFunction_le x hx.le
    have hcos : |Real.cos (t / 2 * Real.log x)| ≤ 1 := Real.abs_cos_le_one _
    calc ‖kcr t x‖
        = |thetaFunction x| * x ^ (-3 / 4 : ℝ) * |Real.cos (t / 2 * Real.log x)| := by
          rw [kcr, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp]
      _ ≤ |thetaFunction x| * x ^ (-3 / 4 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hcos (by positivity)
      _ ≤ (thetaFunction 1 * Real.exp (-(π * (x - 1)))) * x ^ (-3 / 4 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hψ hp) zero_le_one
      _ = (thetaFunction 1 * Real.exp π) *
            (x ^ (-3 / 4 : ℝ) * Real.exp (-π * x)) := by
          rw [exp_shift]; ring

/-- `ψ′(x)·u(x)` est intégrable sur `Ioi 1`. -/
lemma integrableOn_theta'_mul_ucr (t : ℝ) :
    IntegrableOn (fun x : ℝ => Fact64IPP.thetaFunction' x * ucr t x) (Set.Ioi 1) := by
  refine integrableOn_of_continuousOn_le (s := 1 / 4)
    (C := (-deriv thetaFunction 1) * Real.exp π * (1 / 4 + |t| / 2)) (by norm_num) ?_ ?_
  · exact continuousOn_thetaFunction'_one.mul (continuousOn_ucr t)
  · intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hψ := abs_thetaFunction'_le x hx.le
    have hu := abs_ucr_le t x hx0.le
    have hnn : 0 ≤ (-deriv thetaFunction 1) * Real.exp (-(π * (x - 1))) :=
      le_trans (abs_nonneg _) hψ
    calc ‖Fact64IPP.thetaFunction' x * ucr t x‖
        = |Fact64IPP.thetaFunction' x| * |ucr t x| := by
          rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ((-deriv thetaFunction 1) * Real.exp (-(π * (x - 1)))) *
            (x ^ (1 / 4 : ℝ) * (1 / 4 + |t| / 2)) :=
          mul_le_mul hψ hu (abs_nonneg _) hnn
      _ = ((-deriv thetaFunction 1) * Real.exp π * (1 / 4 + |t| / 2)) *
            (x ^ (1 / 4 : ℝ) * Real.exp (-π * x)) := by
          rw [exp_shift]; ring

/-- `(3/2)·x^{1/2}·ψ′(x)·f(x)` est intégrable sur `Ioi 1`. -/
lemma integrableOn_half_theta'_mul_fcr (t : ℝ) :
    IntegrableOn (fun x : ℝ => (3 / 2) * x ^ (1 / 2 : ℝ) *
      Fact64IPP.thetaFunction' x * fcr t x) (Set.Ioi 1) := by
  refine integrableOn_of_continuousOn_le (s := 1 / 4)
    (C := (3 / 2) * (-deriv thetaFunction 1) * Real.exp π) (by norm_num) ?_ ?_
  · exact ((continuousOn_const.mul (continuousOn_rpow_const (1 / 2))).mul
      continuousOn_thetaFunction'_one).mul (continuousOn_fcr t)
  · intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hp : (0 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hψ := abs_thetaFunction'_le x hx.le
    have hf := abs_fcr_le t x hx0.le
    have hnn : 0 ≤ (-deriv thetaFunction 1) * Real.exp (-(π * (x - 1))) :=
      le_trans (abs_nonneg _) hψ
    calc ‖(3 / 2) * x ^ (1 / 2 : ℝ) * Fact64IPP.thetaFunction' x * fcr t x‖
        = (3 / 2) * x ^ (1 / 2 : ℝ) *
            (|Fact64IPP.thetaFunction' x| * |fcr t x|) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_of_nonneg hp]
          ring
      _ ≤ (3 / 2) * x ^ (1 / 2 : ℝ) *
            (((-deriv thetaFunction 1) * Real.exp (-(π * (x - 1)))) * x ^ (-1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |Fact64IPP.thetaFunction' x| * |fcr t x| ≤
                ((-deriv thetaFunction 1) * Real.exp (-(π * (x - 1)))) * |fcr t x| :=
                mul_le_mul_of_nonneg_right hψ (abs_nonneg _)
            _ ≤ ((-deriv thetaFunction 1) * Real.exp (-(π * (x - 1)))) *
                  x ^ (-1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left hf hnn
      _ = ((3 / 2) * (-deriv thetaFunction 1) * Real.exp π) *
            ((x ^ (1 / 2 : ℝ) * x ^ (-1 / 4 : ℝ)) * Real.exp (-π * x)) := by
          rw [exp_shift]; ring
      _ = ((3 / 2) * (-deriv thetaFunction 1) * Real.exp π) *
            (x ^ (1 / 4 : ℝ) * Real.exp (-π * x)) := by
          rw [rpow_mul_rpow x hx0]; norm_num

/-- `x^{3/2}·ψ″(x)·f(x)` est intégrable sur `Ioi 1`. -/
lemma integrableOn_three_halves_theta''_mul_fcr (t : ℝ) :
    IntegrableOn (fun x : ℝ => x ^ (3 / 2 : ℝ) * Fact64IPP.thetaFunction'' x *
      fcr t x) (Set.Ioi 1) := by
  refine integrableOn_of_continuousOn_le (s := 5 / 4)
    (C := Fact64IPP.thetaFunction'' 1 * Real.exp π) (by norm_num) ?_ ?_
  · exact ((continuousOn_rpow_const (3 / 2)).mul continuousOn_thetaFunction''_one).mul
      (continuousOn_fcr t)
  · intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hp : (0 : ℝ) ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hψ := abs_thetaFunction''_le x hx.le
    have hf := abs_fcr_le t x hx0.le
    have hnn : 0 ≤ Fact64IPP.thetaFunction'' 1 * Real.exp (-(π * (x - 1))) :=
      le_trans (abs_nonneg _) hψ
    calc ‖x ^ (3 / 2 : ℝ) * Fact64IPP.thetaFunction'' x * fcr t x‖
        = x ^ (3 / 2 : ℝ) * (|Fact64IPP.thetaFunction'' x| * |fcr t x|) := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp]
          ring
      _ ≤ x ^ (3 / 2 : ℝ) *
            ((Fact64IPP.thetaFunction'' 1 * Real.exp (-(π * (x - 1)))) * x ^ (-1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |Fact64IPP.thetaFunction'' x| * |fcr t x| ≤
                (Fact64IPP.thetaFunction'' 1 * Real.exp (-(π * (x - 1)))) * |fcr t x| :=
                mul_le_mul_of_nonneg_right hψ (abs_nonneg _)
            _ ≤ (Fact64IPP.thetaFunction'' 1 * Real.exp (-(π * (x - 1)))) *
                  x ^ (-1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left hf hnn
      _ = (Fact64IPP.thetaFunction'' 1 * Real.exp π) *
            ((x ^ (3 / 2 : ℝ) * x ^ (-1 / 4 : ℝ)) * Real.exp (-π * x)) := by
          rw [exp_shift]; ring
      _ = (Fact64IPP.thetaFunction'' 1 * Real.exp π) *
            (x ^ (5 / 4 : ℝ) * Real.exp (-π * x)) := by
          rw [rpow_mul_rpow x hx0]; norm_num

/-- `A(x)·(−x^{−5/4}·g(x))` est intégrable sur `Ioi 1`. -/
lemma integrableOn_Acr_mul_deriv_fcr (t : ℝ) :
    IntegrableOn (fun x : ℝ => Acr x * (-(x ^ (-5 / 4 : ℝ)) * gcr t x))
      (Set.Ioi 1) := by
  refine integrableOn_of_continuousOn_le (s := 1 / 4)
    (C := (-deriv thetaFunction 1) * Real.exp π * (1 / 4 + |t| / 2)) (by norm_num) ?_ ?_
  · exact continuousOn_Acr.mul ((continuousOn_rpow_const (-5 / 4)).neg.mul
      (continuousOn_gcr t))
  · intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hp32 : (0 : ℝ) ≤ x ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hp54 : (0 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
    have hψ := abs_thetaFunction'_le x hx.le
    have hg := abs_gcr_le t x
    have hnn : 0 ≤ (-deriv thetaFunction 1) * Real.exp (-(π * (x - 1))) :=
      le_trans (abs_nonneg _) hψ
    calc ‖Acr x * (-(x ^ (-5 / 4 : ℝ)) * gcr t x)‖
        = x ^ (3 / 2 : ℝ) *
            (|Fact64IPP.thetaFunction' x| * (x ^ (-5 / 4 : ℝ) * |gcr t x|)) := by
          rw [Acr, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg hp32, abs_of_nonneg hp54]
          ring
      _ ≤ x ^ (3 / 2 : ℝ) *
            (((-deriv thetaFunction 1) * Real.exp (-(π * (x - 1)))) *
              (x ^ (-5 / 4 : ℝ) * (1 / 4 + |t| / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |Fact64IPP.thetaFunction' x| * (x ^ (-5 / 4 : ℝ) * |gcr t x|) ≤
                ((-deriv thetaFunction 1) * Real.exp (-(π * (x - 1)))) *
                  (x ^ (-5 / 4 : ℝ) * |gcr t x|) :=
                mul_le_mul_of_nonneg_right hψ (by positivity)
            _ ≤ ((-deriv thetaFunction 1) * Real.exp (-(π * (x - 1)))) *
                  (x ^ (-5 / 4 : ℝ) * (1 / 4 + |t| / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hp54) hnn
      _ = ((-deriv thetaFunction 1) * Real.exp π * (1 / 4 + |t| / 2)) *
            ((x ^ (3 / 2 : ℝ) * x ^ (-5 / 4 : ℝ)) * Real.exp (-π * x)) := by
          rw [exp_shift]; ring
      _ = ((-deriv thetaFunction 1) * Real.exp π * (1 / 4 + |t| / 2)) *
            (x ^ (1 / 4 : ℝ) * Real.exp (-π * x)) := by
          rw [rpow_mul_rpow x hx0]; norm_num

/-! ## B5. Les deux intégrations par parties -/

section IPP

/-- `F₁(x) = A(x)·f(x)`. -/
def F1cr (t : ℝ) (x : ℝ) : ℝ := Acr x * fcr t x

/-- `F₂(x) = ψ(x)·u(x)`. -/
def F2cr (t : ℝ) (x : ℝ) : ℝ := thetaFunction x * ucr t x

/-- Dérivée de `F₁` (sur `x > 0`). -/
lemma hasDerivAt_F1cr (t x : ℝ) (hx : 0 < x) :
    HasDerivAt (F1cr t)
      (((3 / 2) * x ^ (1 / 2 : ℝ) * Fact64IPP.thetaFunction' x +
          x ^ (3 / 2 : ℝ) * Fact64IPP.thetaFunction'' x) * fcr t x +
        Acr x * (-(x ^ (-5 / 4 : ℝ)) * gcr t x)) x := by
  have hA := hasDerivAt_Acr x hx
  have hf : HasDerivAt (fcr t) (-(x ^ (-5 / 4 : ℝ)) * gcr t x) x :=
    (hasDerivAt_fcr_raw t x hx).congr_deriv (fcr_deriv_val t x hx)
  exact hA.mul hf

/-- Dérivée de `F₂` (sur `x > 0`). -/
lemma hasDerivAt_F2cr (t x : ℝ) (hx : 0 < x) :
    HasDerivAt (F2cr t)
      (Fact64IPP.thetaFunction' x * ucr t x +
        thetaFunction x * (((t / 2) ^ 2 + 1 / 16) * x ^ (-3 / 4 : ℝ) *
          Real.cos (t / 2 * Real.log x))) x := by
  have hθ : HasDerivAt thetaFunction (Fact64IPP.thetaFunction' x) x :=
    fact62_thetaFunction_deriv x hx
  have hu : HasDerivAt (ucr t)
      (((t / 2) ^ 2 + 1 / 16) * x ^ (-3 / 4 : ℝ) *
        Real.cos (t / 2 * Real.log x)) x :=
    (hasDerivAt_ucr_raw t x hx).congr_deriv (ucr_deriv_val t x hx)
  exact hθ.mul hu

/-- Continuité de `Acr` en `1`. -/
lemma continuousAt_Acr_one : ContinuousAt Acr 1 :=
  (Real.continuousAt_rpow_const 1 (3 / 2) (Or.inl one_ne_zero)).mul
    (Fact64IPP.fact64_thetaFunction'_deriv 1 zero_lt_one).continuousAt

/-- Continuité de `g(x)` en `1`. -/
lemma continuousAt_gcr_one (t : ℝ) : ContinuousAt (gcr t) 1 := by
  have hlog : ContinuousAt (fun x : ℝ => t / 2 * Real.log x) 1 :=
    continuousAt_const.mul (Real.continuousAt_log one_ne_zero)
  have h1 : ContinuousAt (fun x : ℝ => (1 / 4 : ℝ) * Real.cos (t / 2 * Real.log x)) 1 :=
    continuousAt_const.mul hlog.cos
  have h2 : ContinuousAt (fun x : ℝ => (t / 2) * Real.sin (t / 2 * Real.log x)) 1 :=
    continuousAt_const.mul hlog.sin
  exact h1.add h2

/-- Continuité de `f` en `1`. -/
lemma continuousAt_fcr_one (t : ℝ) : ContinuousAt (fcr t) 1 :=
  (Real.continuousAt_rpow_const 1 (-1 / 4) (Or.inl one_ne_zero)).mul
    ((continuousAt_const.mul (Real.continuousAt_log one_ne_zero)).cos)

/-- Continuité de `u` en `1`. -/
lemma continuousAt_ucr_one (t : ℝ) : ContinuousAt (ucr t) 1 :=
  (Real.continuousAt_rpow_const 1 (1 / 4) (Or.inl one_ne_zero)).mul
    (continuousAt_gcr_one t)

lemma continuousAt_F1cr_one (t : ℝ) : ContinuousAt (F1cr t) 1 :=
  continuousAt_Acr_one.mul (continuousAt_fcr_one t)

lemma continuousAt_F2cr_one (t : ℝ) : ContinuousAt (F2cr t) 1 :=
  (fact62_thetaFunction_deriv 1 zero_lt_one).continuousAt.mul (continuousAt_ucr_one t)

/-- `F₁(1) = ψ′(1)`. -/
lemma F1cr_one (t : ℝ) : F1cr t 1 = Fact64IPP.thetaFunction' 1 := by
  unfold F1cr Acr fcr
  simp [Real.log_one]

/-- `u(1) = 1/4`. -/
lemma ucr_one (t : ℝ) : ucr t 1 = 1 / 4 := by
  unfold ucr gcr
  simp [Real.log_one]

/-- `F₂(1) = ψ(1)/4`. -/
lemma F2cr_one (t : ℝ) : F2cr t 1 = thetaFunction 1 / 4 := by
  unfold F2cr
  rw [ucr_one]
  ring

end IPP

/-!
## État de la tâche — ce qui reste (B4 / B5 / B6)

Acquis dans ce fichier (compilé : `lake build RiemannHypothesis.Fact63XiBridgeB` = OK) :

* **B1** `completedZeta_specialize` :
  `Λ₀(½+it) = ∫_I ↑(2·ψ(x)·x^{−3/4}·cos(½·t·log x))` ;
* **B2** `summable_g62`, `summable_g62'`, `summable_g62''`, `exp_decay_step`,
  `thetaFunction_le`, `abs_deriv_theta_le`, `abs_thetaFunction''_le` :
  décroissance exponentielle de `ψ`, `ψ′`, `ψ″` sur `[1,∞)` ;
* **B3** `hasDerivAt_fcr_raw`, `fcr_deriv_val` (`f′ = −x^{−5/4}g`),
  `hasDerivAt_ucr_raw`, `ucr_deriv_val` (`u′ = (c²+1/16)x^{−3/4}cos`),
  `hasDerivAt_Acr` (`A′ = (3/2)x^{1/2}ψ′ + x^{3/2}ψ″`).

### Reste à faire

**B4 — intégrabilité sur `I = Set.Ioi 1`** (`Integrable.mono'` + `IntegrableOn.mono_set`) :
* `IntegrableOn (fun x => x ^ s * Real.exp (-π * x)) I` pour `s > -1`, via
  `integrableOn_rpow_mul_exp_neg_mul_rpow` (`p = 1`, `b = π`) puis `mono_set` ;
* majorants de B2 ⇒ chaque produit (`ψ·x^{−3/4}cos`, `ψ′·u`, `A′·f`) est dominé par
  `C·x^s·e^{−πx}` avec `s ∈ {−3/4, 1/4, 5/4}` ;
* mesurabilité : `ContinuousOn ψ (Ioi 0)` et `ContinuousOn ψ′ (Ioi 0)` immédiats
  (`fact62_thetaFunction_deriv`, `fact64_thetaFunction'_deriv`) ; `ContinuousOn ψ″ (Ioi 1)`
  via `continuousOn_tsum` sur `Ioi (x/2)` avec le majorant sommable
  `u n = ((n:ℝ)^2*π)^2 * e^{−π n² (x/2)}`.

**B5 — les deux IPP** (`MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`) :
* (1) `F₁ = A·f` : `∫_I F₁′ = −A(1)f(1) = −ψ′(1)` et
  `F₁′ = A′f + A·f′ = A′f − ψ′·u`  (`hasDerivAt_Acr`, `fcr_deriv_val`) ;
* (2) `F₂ = ψ·u` : `∫_I F₂′ = −ψ(1)u(1) = −ψ(1)/4` et
  `F₂′ = ψ′u + ψ·u′ = ψ′u + (c²+1/16)·ψ·x^{−3/4}cos(c log x)`
  (`fact64_thetaFunction'_eq_deriv`, `ucr_deriv_val`) ;
* bords nuls en `+∞` : `A·f → 0` et `ψ·u → 0` (exponentielle × puissance).

**B6 — assemblage** :
* `K = ∫_I ψ·x^{−3/4}·cos(c log x)` (réel), `Λ₀(½+it) = ↑(2K)` par `integral_ofReal` + B1 ;
* `(1/2)·s·(s−1) = −(2c² + 1/8)` pour `s = ½+it` (`push_cast; ring`) ;
* `4·∫_I A′f = (−4ψ′(1) − ψ(1)) − (4c²+¼)·K = ½ − (4c²+¼)·K` via `fact64_theta_deriv_const` ;
* `Xi_function t = 4·∫_I A′f` par définition, en réécrivant l'intégrande avec
  `Filter.EventuallyEq.deriv_eq` (`deriv ψ = ψ′` sur `Ioi 0`) ;
* conclure `Xi_complex (t:ℂ) = ↑(Xi_function t)` par `Complex.ofReal_inj`.

**B7 — raccordement final** (à faire d'un commun accord, hors de ce fichier) :
déplacer `Xi_complex` dans un module importé par `E3Convergence` (sinon cycle d'imports),
y remplacer `axiom Xi_complex_agrees` par la preuve ci-dessus, puis vérifier que
`#print axioms riemannHypothesis_proved` ne contient plus `Xi_complex_agrees`.
-/

end Fact63B
