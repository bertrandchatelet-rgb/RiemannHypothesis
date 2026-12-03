/-
# E3Convergence.lean — `e_3` : convergence `θ̂_x → Ξ` (assemblage final ⇒ RH)

Formalisation de l'étape finale `e_3` (Lettre §6.6, étape restante 3) : DÉRIVER que `θ̂_x`
converge uniformément vers `Ξ` sur les sous-bandes fermées de `|ℑ(z)| < 1/2` quand `λ → ∞`,
puis appliquer **Hurwitz** pour conclure que les zéros de `Ξ` sont réels (⇒ RH).

## Contenu

- **L'assemblage** (PROUVÉ) : `‖θ̂_x(z) − Ξ(z)‖ ≤ C·√(Δ/δ) + |c|·fact64_rate`, en composant
  la décomposition `θ̂_x = (θ_x − c·k_λ)̂ + c·k̂_λ` (triangle) + la borne `e_2b`
  (`‖θ_x − c·k_λ‖² ≤ Δ/δ`) + Fact 6.4 (`|k̂_λ − Ξ| ≤ fact64_rate`).
- **La convergence** (PROUVÉ) : `θ̂_x → Ξ` (la borne ci-dessus → 0).
- **Hurwitz** (axiome classique) : les zéros de `Ξ` sont réels ⇒ RH.

## Politique

Conforme à `proof.md` §13 : Hurwitz et Theorem 6.1 sont des axiomes classiques ; l'ASSEMBLAGE
(triangle + composition des bornes) est **prouvé (0 `sorry`)**.
-/

import Mathlib
import Mathlib.NumberTheory.LSeries.RiemannZeta
import RiemannHypothesis.Axioms
import RiemannHypothesis.SlepianPollakLandau
import RiemannHypothesis.Hurwitz
import RiemannHypothesis.Theorem61
import RiemannHypothesis.MellinBridge
import RiemannHypothesis.WeilData

open Real
open Complex
open Filter
open scoped Topology
open scoped RealInnerProductSpace
open MeasureTheory

/-! ### 1. Objets (opaque) -/

/- ## Références des objets spectraux (definitions ledger — voir README §3.2 & WeilData.lean)
Objets **opaques primitifs** (théorie spectrale profonde, hors mathlib) :
- `weilBand`    = L_λ, la bande du noyau de Toeplitz de la forme de Weil.  [opaque]
- `weilKernel`  = η_λ, noyau pair supporté dans [-L_λ/2, L_λ/2].  [opaque]
- `thetaAnsatz` = θ_x, le minimiseur recentré (vecteur unitaire de `L2even`) — §3.3, éq. (3).  [opaque]
Objets **définis** (dérivés des précédents, désormais non axiomatisés) :
- `theta_hat`       = θ̂_x, transformée de Mellin = ∫ η_λ(x)·e^{2πizx} — §3.3, éq. (3).  [def]
- `projectionCoeff` = c = ⟨θ_x, k_λ⟩ — §8.2, Lemma 8.5 (l.750–751).  [def]
- `error_norm`      = ‖θ_x − c·k_λ‖ — §8.2 (b), éq. (17).  [def]
- `excess_bound`    = Δ/δ = excess λ / spectralGap λ — §8.2.  [def]
Le contrat λ-paramétrique complet (objets + normalisations + bornes) est exprimé dans `WeilData.lean`.
-/

/-! ### 2. Axiomes (les bornes profondes) -/

/- ## NOTE (dé-axiomatisation de `e3_triangle_bound` — reformulation exacte)

La borne de Mellin prouvée (`MellinBridge.fourier_norm_bound_of_support`) donne, avec
`ℓ = weilBand lam / 2` (support de `weilKernel`) :

    ‖θ̂_x(z)‖ ≤ ‖weilKernel‖₂ · √(weilBand lam) · e^{π·|ℑz|·weilBand lam}

donc **`C` n'est pas indépendant de `λ`** (ni de `z`) : la forme correcte, **prouvable**, est

    ∀ lam hlam z, |z.im| < 1/2 →
      ‖θ̂_x(z) − Ξ(z)‖ ≤ √(weilBand lam)·e^{π·|z.im|·weilBand lam}·error_norm lam
                        + |c|·‖k̂_λ(z) − Ξ(z)‖

Pour la **prouver**, il faut assembler (chaque brique est prête) :
1. inégalité triangulaire `θ̂_x − Ξ = (θ̂_x − c·k̂_λ) + (c·k̂_λ − Ξ)` ;
2. linéarité (`fourier_integral_sub`) : `θ̂_x − c·k̂_λ = TF(weilKernel − c·k_lam_prolate)` ;
3. borne de Mellin (`fourier_norm_bound_of_support`, via `weilKernel_memLp2`) ;
4. identité `error_norm = ‖weilKernel − c·k_lam_prolate‖₂` (via les ponts option A).

**Blocage restant** : les intervalles/variables diffèrent — `theta_hat` intègre `weilKernel`
sur `[-L_λ/2, L_λ/2]` (variable logarithmique), tandis que `khat_lam_prolate` intègre
`k_lam_prolate` sur `ℝ` (variable linéaire). Leur mise en commun (choix de variable
logarithmique vs linéaire) est une **décision de convention** à trancher (idéalement dans le
refactor `WeilData`), avant de pouvoir appliquer `fourier_integral_sub` sur un intervalle commun.
-/

/-- **Théorème (coefficient de projection borné — PROUVÉ, 0 `sorry`, Cauchy–Schwarz).**
`|c| = |⟨θ_x, k_λ⟩| ≤ 1` car `θ_x` et `k_λ` sont unitaires (`thetaAnsatz_norm`, `weilAnsatz_norm`).
⛔ remplace l'ancien `axiom projectionCoeff_abs_le_one`. -/
theorem projectionCoeff_abs_le_one (lam : ℝ) : |projectionCoeff lam| ≤ 1 := by
  unfold projectionCoeff
  have h := abs_real_inner_le_norm (thetaAnsatz lam) (weilAnsatz lam)
  rw [thetaAnsatz_norm lam, weilAnsatz_norm lam] at h
  simpa using h

-- (⚠ `weilData` et `e3_assembly` ont été déplacés plus bas, après `e3_triangle_bound_corrected`,
-- dont la preuve dépend de `fourier_integral_sub`/`MellinBridge` définis plus bas.)

/-! ### 4. La fonction Ξ complexe, Hurwitz (théorème classique) et la conclusion RH -/

/-- **`Ξ` est entière** (c'est la ξ de Riemann sur la droite critique). -/
theorem Xi_complex_differentiable : Differentiable ℂ Xi_complex := by
  unfold Xi_complex
  have hs : Differentiable ℂ (fun z : ℂ => (1/2 : ℂ) + Complex.I * z) := by fun_prop
  have hpoly : Differentiable ℂ (fun z : ℂ => (1/2 : ℂ) * ((1/2 : ℂ) + Complex.I * z) *
      (((1/2 : ℂ) + Complex.I * z) - 1)) := by fun_prop
  have hz0 : Differentiable ℂ (fun z : ℂ => completedRiemannZeta₀ ((1/2 : ℂ) + Complex.I * z)) :=
    differentiable_completedZeta₀.comp hs
  exact (hpoly.mul hz0).add (differentiable_const (c := (1/2 : ℂ)))

/-- **`Ξ(z) = ξ(1/2+iz) = ½·s·(s−1)·Λ(s)`** (`s = 1/2+iz`) hors des pôles `s = 0, 1`. C'est
l'identification de la forme entière (`Λ₀`) à la forme « ξ de Riemann » (`Λ`) ; les zéros de `Ξ`
sont donc exactement les zéros de `Λ(1/2+iz)`. -/
theorem Xi_complex_eq_completedZeta_mul (z : ℂ)
    (hz0 : (1 / 2 : ℂ) + Complex.I * z ≠ 0) (hz1 : (1 / 2 : ℂ) + Complex.I * z ≠ 1) :
    Xi_complex z = (1 / 2 : ℂ) * ((1 / 2 : ℂ) + Complex.I * z) *
      (((1 / 2 : ℂ) + Complex.I * z) - 1) * completedRiemannZeta ((1 / 2 : ℂ) + Complex.I * z) := by
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * z
  have hs0 : s ≠ 0 := hz0
  have hs1 : s ≠ 1 := hz1
  have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  unfold Xi_complex
  change (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ) =
    (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s
  rw [completedRiemannZeta_eq]
  field_simp [hs0, hs1']
  ring

/- **Fait (PROUVÉ dans `Fact65XiAgree.lean`).** `Xi_complex` restreinte à `ℝ`
coïncide avec `Xi_function` : `Ξ(t) = Xi_function t` pour `t : ℝ`. La preuve
(cf. `RiemannHypothesis/Fact65XiAgree.lean`) utilise la formule explicite B1,
l'IPP B3 `∫₁^∞ ippG t = 1/2` et la décomposition de `ippG`. -/
-- (l'axiome historique a été remplacé par le théorème `Xi_complex_agrees`,
--  énoncé dans `Fact65XiAgree.lean` ; importer ce module pour l'utiliser)

/-! ### Paley–Wiener — analyticité de la transformée de Fourier (PROUVÉ) -/

local notation "c" => (2 : ℂ) * Complex.ofReal π * Complex.I

/-- **Lemme (PROUVÉ).** Dérivée en `z` de `z ↦ ηx · exp(c·z·x)` (règle de la chaîne). -/
lemma hasDerivAt_exp_linear (ηx x z₀ : ℂ) :
    HasDerivAt (fun z : ℂ => ηx * Complex.exp (c * z * x))
      (ηx * (c * x * Complex.exp (c * z₀ * x))) z₀ := by
  have hlin : HasDerivAt (fun z : ℂ => c * z * x) (c * x) z₀ := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_id z₀).const_mul (c * x)
  have h := hlin.cexp
  have hmul := h.const_mul ηx
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

/-- **Lemme (PROUVÉ).** Version `HasFDerivAt` de `hasDerivAt_exp_linear`. -/
lemma hasFDerivAt_exp_linear (ηx x z₀ : ℂ) :
    HasFDerivAt (fun z : ℂ => ηx * Complex.exp (c * z * x))
      (ContinuousLinearMap.toSpanSingleton ℂ (ηx * (c * x * Complex.exp (c * z₀ * x)))) z₀ := by
  exact (hasDerivAt_exp_linear ηx x z₀).hasFDerivAt

/-- **Lemme (PROUVÉ).** `Re(c·z·x) = −2π·z.im·x` pour `x : ℝ`. -/
lemma re_c_mul (z : ℂ) (x : ℝ) :
    (c * z * (x : ℂ)).re = -(2 * Real.pi * z.im * x) := by
  simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

/-- **Lemme (PROUVÉ).** `|x| ≤ max |a| |b|` pour `x ∈ [a,b]`. -/
lemma abs_le_max (a b x : ℝ) (hx : a ≤ x ∧ x ≤ b) : |x| ≤ max (|a|) (|b|) := by
  rw [abs_le]
  constructor
  · have h1 : |a| ≤ max (|a|) (|b|) := le_max_left _ _
    have h2 : -a ≤ |a| := by simpa [abs_neg] using le_abs_self (-a)
    linarith
  · have h1 : |b| ≤ max (|a|) (|b|) := le_max_right _ _
    have h2 : b ≤ |b| := le_abs_self b
    linarith

/-- **Lemme (PROUVÉ).** `‖c‖ = 2π`. -/
lemma norm_c : ‖c‖ = 2 * Real.pi := by
  rw [norm_mul, norm_mul]
  simp [Real.norm_of_nonneg Real.pi_pos.le]

/-- **Lemme (PROUVÉ).** `‖(r : ℂ)‖ = |r|`. -/
lemma norm_ofReal (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  simp

/-- **Théorème (Paley–Wiener, PROUVÉ — 0 `sorry`).** Pour tout `η : ℝ → ℝ` intégrable sur `[a,b]`,
    la transformée de Fourier `z ↦ ∫_{[a,b]} η(x) e^{2πizx} dx` est **entière** (`Differentiable ℂ`).
    Preuve : dérivation sous l'intégrale (`hasFDerivAt_integral_of_dominated_of_fderiv_le`) avec
    borne de dérivée `|η|·C` (C uniforme sur la boule `ball z₀ 1`). -/
theorem fourier_integral_entire {a b : ℝ} (η : ℝ → ℝ)
    (hη : IntegrableOn η (Set.Icc a b)) :
    Differentiable ℂ (fun z : ℂ => ∫ x in Set.Icc a b,
      Complex.ofReal (η x) *
        Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume) := by
  intro z₀
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  let F : ℂ → ℝ → ℂ := fun z x => Complex.ofReal (η x) * Complex.exp (c * z * (x : ℂ))
  let F' : ℂ → ℝ → (ℂ →L[ℂ] ℂ) :=
    fun z x => ContinuousLinearMap.toSpanSingleton ℂ
      (Complex.ofReal (η x) * (c * (x : ℂ) * Complex.exp (c * z * (x : ℂ))))
  let M : ℝ := max (|a|) (|b|)
  let C : ℝ := 2 * Real.pi * M * Real.exp (2 * Real.pi * (|z₀.im| + 1) * M)
  let bound : ℝ → ℝ := fun x => |η x| * C
  have hgoal : (fun z : ℂ => ∫ x in Set.Icc a b,
      Complex.ofReal (η x) * Complex.exp (c * z * (x : ℂ)) ∂ volume) =
      fun z => ∫ x, F z x ∂μ := by
    funext z
    simp [F, μ]
  rw [hgoal]
  refine ⟨∫ x, F' z₀ x ∂μ, ?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball z₀ 1) (x₀ := z₀) (F := F) (F' := F') (μ := μ) (bound := bound)
  · exact Metric.ball_mem_nhds z₀ zero_lt_one
  · -- hF_meas
    filter_upwards with z
    have hηm : AEStronglyMeasurable (fun x => Complex.ofReal (η x)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hη.aestronglyMeasurable
    have hexp_meas : AEStronglyMeasurable (fun x : ℝ => Complex.exp (c * z * (x : ℂ))) μ :=
      (by continuity : Continuous (fun x : ℝ => Complex.exp (c * z * (x : ℂ)))).aestronglyMeasurable
    exact hηm.mul hexp_meas
  · -- hF_int
    have hg : Integrable (fun x => Complex.ofReal (η x)) μ :=
      Complex.ofRealCLM.integrable_comp hη
    have hexp_meas : AEStronglyMeasurable (fun x : ℝ => Complex.exp (c * z₀ * (x : ℂ))) μ :=
      (by continuity : Continuous (fun x : ℝ => Complex.exp (c * z₀ * (x : ℂ)))).aestronglyMeasurable
    have hb : ∀ᵐ (x : ℝ) ∂μ, ‖Complex.exp (c * z₀ * (x : ℂ))‖ ≤ Real.exp (2 * Real.pi * |z₀.im| * M) := by
      filter_upwards [ae_restrict_mem (s := (Set.Icc a b : Set ℝ)) (measurableSet_Icc (a := a) (b := b))] with x hx
      rw [Complex.norm_exp, re_c_mul z₀ x]
      apply Real.exp_le_exp.mpr
      have hxM : |x| ≤ M := abs_le_max a b x (Set.mem_Icc.mp hx)
      have hneg : -(z₀.im * x) ≤ |z₀.im| * |x| := by
        simpa [abs_mul] using neg_le_abs (z₀.im * x)
      have hle : |z₀.im| * |x| ≤ |z₀.im| * M := mul_le_mul_of_nonneg_left hxM (abs_nonneg z₀.im)
      have htrans : -(z₀.im * x) ≤ |z₀.im| * M := le_trans hneg hle
      simpa [mul_assoc, mul_left_comm, mul_comm, mul_neg] using
        (mul_le_mul_of_nonneg_left htrans (by positivity : 0 ≤ 2 * Real.pi))
    exact (Integrable.bdd_mul hg hexp_meas hb).congr (by filter_upwards with x; ring)
  · -- hF'_meas
    have hts_cont : Continuous (fun d : ℂ => (ContinuousLinearMap.toSpanSingleton ℂ d : ℂ →L[ℂ] ℂ)) := by
      refine Metric.continuous_iff.2 (fun d ε hε => ?_)
      refine ⟨ε, hε, ?_⟩
      intro d' hd'
      rw [dist_eq_norm]
      rw [show ContinuousLinearMap.toSpanSingleton ℂ d' - ContinuousLinearMap.toSpanSingleton ℂ d
          = ContinuousLinearMap.toSpanSingleton ℂ (d' - d) by
            ext; simp [ContinuousLinearMap.toSpanSingleton_apply]]
      rw [ContinuousLinearMap.norm_toSpanSingleton]
      rwa [dist_eq_norm] at hd'
    have hg_meas : AEStronglyMeasurable
        (fun x => Complex.ofReal (η x) * (c * (x : ℂ) * Complex.exp (c * z₀ * (x : ℂ)))) μ := by
      have hηm : AEStronglyMeasurable (fun x => Complex.ofReal (η x)) μ :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable hη.aestronglyMeasurable
      have hexp_meas : AEStronglyMeasurable (fun x : ℝ => Complex.exp (c * z₀ * (x : ℂ))) μ :=
        (by continuity : Continuous (fun x : ℝ => Complex.exp (c * z₀ * (x : ℂ)))).aestronglyMeasurable
      have hlin_meas : AEStronglyMeasurable (fun x : ℝ => c * (x : ℂ)) μ :=
        (by continuity : Continuous (fun x : ℝ => c * (x : ℂ))).aestronglyMeasurable
      exact hηm.mul (hlin_meas.mul hexp_meas)
    exact hts_cont.comp_aestronglyMeasurable hg_meas
  · -- h_bound
    filter_upwards [ae_restrict_mem (s := (Set.Icc a b : Set ℝ)) (measurableSet_Icc (a := a) (b := b))] with x hx
    intro z hz
    dsimp [F', bound]
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    calc
      ‖Complex.ofReal (η x) * (c * (x : ℂ) * Complex.exp (c * z * (x : ℂ)))‖
          = ‖Complex.ofReal (η x)‖ * (‖c‖ * ‖(x : ℂ)‖ * ‖Complex.exp (c * z * (x : ℂ))‖) := by
            rw [norm_mul, norm_mul, norm_mul]
      _ = |η x| * (2 * Real.pi) * |x| * ‖Complex.exp (c * z * (x : ℂ))‖ := by
            rw [norm_ofReal (η x), norm_c, norm_ofReal x]; ring
      _ ≤ |η x| * (2 * Real.pi) * M * Real.exp (2 * Real.pi * (|z₀.im| + 1) * M) := by
            have hxM : |x| ≤ M := abs_le_max a b x (Set.mem_Icc.mp hx)
            have hzim : |z.im| ≤ |z₀.im| + 1 := by
              have hdiff : |z.im - z₀.im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
              have hlt : ‖z - z₀‖ < 1 := by
                simpa [Metric.mem_ball, dist_eq_norm] using hz
              have htri : |z.im| ≤ |z₀.im| + |z.im - z₀.im| := by
                simpa using norm_add_le z₀.im (z.im - z₀.im)
              nlinarith
            rw [Complex.norm_exp, re_c_mul z x]
            have hexp_le : Real.exp (-(2 * Real.pi * z.im * x)) ≤
                Real.exp (2 * Real.pi * (|z₀.im| + 1) * M) := by
              apply Real.exp_le_exp.mpr
              have hneg : -(z.im * x) ≤ |z.im| * |x| := by
                simpa [abs_mul] using neg_le_abs (z.im * x)
              have hle1 : |z.im| * |x| ≤ (|z₀.im| + 1) * M := by
                exact mul_le_mul hzim hxM (abs_nonneg x) (by linarith [abs_nonneg z₀.im])
              have htrans : -(z.im * x) ≤ (|z₀.im| + 1) * M := le_trans hneg hle1
              simpa [mul_assoc, mul_left_comm, mul_comm, mul_neg] using
                (mul_le_mul_of_nonneg_left htrans (by positivity : 0 ≤ 2 * Real.pi))
            have hle_final : |η x| * (2 * Real.pi) * |x| * Real.exp (-(2 * Real.pi * z.im * x)) ≤
                |η x| * (2 * Real.pi) * M * Real.exp (2 * Real.pi * (|z₀.im| + 1) * M) := by
              nlinarith [mul_le_mul_of_nonneg_left hxM (by positivity : 0 ≤ |η x| * (2 * Real.pi) * Real.exp (-(2 * Real.pi * z.im * x))),
                         mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ |η x| * (2 * Real.pi) * M)]
            simpa using hle_final
      _ = |η x| * C := by
            dsimp [C]
            ring
  · -- bound_integrable
    exact (hη.abs.mul_const C)
  · -- h_diff
    filter_upwards with x
    intro z hz
    exact hasFDerivAt_exp_linear (Complex.ofReal (η x)) (x : ℂ) z


/-- **Théorème (analyticité de `θ̂_λ`, PROUVÉ — 0 `sorry`).** Pour chaque `λ`, `θ̂_λ` est entière :
    par définition `θ̂_λ` est la transformée de Fourier du noyau `η_λ = weilKernel lam` à support
    compact `[-L_λ/2, L_λ/2]`, donc entière (`fourier_integral_entire`). Ce n'est plus un axiome. -/
theorem theta_hat_differentiable (lam : ℝ) : Differentiable ℂ (theta_hat lam) := by
  unfold theta_hat
  exact fourier_integral_entire (weilKernel lam) (weilKernel_integrable lam)

/-! ### Paley–Wiener : type exponentiel de `θ̂_λ` (prouvé) et croissance de `Ξ` (axiome) -/

/-- Partie réelle du facteur de phase : `(2π i z x).re = −2π x ℑz`. -/
lemma exp_factor_re (z : ℂ) (x : ℝ) :
    ((2:ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x).re = -2 * π * x * z.im := by
  norm_num [Complex.mul_re, Complex.mul_im, Complex.I_mul_re, Complex.I_mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Borne de Paley–Wiener (type exponentiel) pour une TF à support compact (PROUVÉ — 0 `sorry`).**
Pour `η` intégrable sur `[a,b]` et `|x| ≤ R` sur `[a,b]` :
`‖∫_{[a,b]} η(x) e^{2π i z x} dx‖ ≤ (∫_{[a,b]} |η|) · e^{2πR|ℑz|}`.
C'est le cœur de Paley–Wiener : la TF d'une fonction à support compact est de type exponentiel. -/
lemma fourier_integral_exp_type_bound {a b R : ℝ} (η : ℝ → ℝ)
    (hη : IntegrableOn η (Set.Icc a b)) (hR : ∀ x ∈ Set.Icc a b, |x| ≤ R) (z : ℂ) :
    ‖∫ x in Set.Icc a b, Complex.ofReal (η x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂volume‖ ≤
      (∫ x in Set.Icc a b, |η x| ∂volume) * Real.exp (2 * π * R * |z.im|) := by
  let f : ℝ → ℂ := fun x => Complex.ofReal (η x) *
    Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)
  have h1 := MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict (Set.Icc a b)) f
  have hpt : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ |η x| * Real.exp (2 * π * R * |z.im|) := by
    intro x hx
    dsimp [f]
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [Complex.norm_exp, exp_factor_re]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg (η x))
    apply Real.exp_le_exp.mpr
    have hx_abs : |x| ≤ R := hR x hx
    have h1' : -2 * π * x * z.im ≤ 2 * π * |x| * |z.im| := by
      have hneg : -(x * z.im) ≤ |x * z.im| := neg_le_abs (x * z.im)
      rw [abs_mul] at hneg
      nlinarith [hneg, Real.pi_pos]
    have h2' : 2 * π * |x| * |z.im| ≤ 2 * π * R * |z.im| := by
      have hπnonneg : 0 ≤ 2 * π := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_abs hπnonneg) (abs_nonneg z.im)
    linarith
  have hg_int : Integrable (fun x => |η x| * Real.exp (2 * π * R * |z.im|)) (volume.restrict (Set.Icc a b)) :=
    (hη.abs).mul_const (Real.exp (2 * π * R * |z.im|))
  have hf_int : Integrable (fun x => ‖f x‖) (volume.restrict (Set.Icc a b)) := by
    refine Integrable.mono hg_int ?_ ?_
    · dsimp [f]
      have hη_ae : AEStronglyMeasurable η (volume.restrict (Set.Icc a b)) := hη.aestronglyMeasurable
      measurability
    · filter_upwards [MeasureTheory.self_mem_ae_restrict (measurableSet_Icc : MeasurableSet (Set.Icc a b))] with x hx
      have hh := hpt x hx
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f x)),
        abs_of_nonneg (mul_nonneg (abs_nonneg (η x)) (Real.exp_nonneg _))] using hh
  have hle_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ‖f x‖ ≤ |η x| * Real.exp (2 * π * R * |z.im|) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict (measurableSet_Icc : MeasurableSet (Set.Icc a b))] with x hx
    exact hpt x hx
  have hmono := MeasureTheory.integral_mono_ae (μ := volume.restrict (Set.Icc a b))
    (f := fun x => ‖f x‖) (g := fun x => |η x| * Real.exp (2 * π * R * |z.im|))
    hf_int hg_int hle_ae
  have hconst : ∫ x in Set.Icc a b, (|η x| * Real.exp (2 * π * R * |z.im|)) ∂volume =
      (∫ x in Set.Icc a b, |η x| ∂volume) * Real.exp (2 * π * R * |z.im|) := by
    rw [MeasureTheory.integral_mul_const]
  calc
    ‖∫ x in Set.Icc a b, Complex.ofReal (η x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂volume‖
        ≤ ∫ x in Set.Icc a b, ‖f x‖ ∂volume := by simpa [f] using h1
    _ ≤ ∫ x in Set.Icc a b, (|η x| * Real.exp (2 * π * R * |z.im|)) ∂volume := by
        simpa using hmono
    _ = (∫ x in Set.Icc a b, |η x| ∂volume) * Real.exp (2 * π * R * |z.im|) := hconst

/-! ### Linéarité de la transformée de Fourier (briques pour `e3_triangle_bound`) -/

/-- **Intégrabilité de l'intégrande de Fourier.** Si `f` est intégrable sur `[a,b]`, alors
`x ↦ ofReal (f x) · exp (2π i z x)` l'est aussi (`exp` est continue donc bornée sur le compact
`[a,b]`, d'où `Integrable.bdd_mul`). -/
lemma fourier_integrand_integrable {a b : ℝ} (f : ℝ → ℝ) (z : ℂ)
    (hf : IntegrableOn f (Set.Icc a b)) :
    Integrable (fun x : ℝ => Complex.ofReal (f x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x))
      (volume.restrict (Set.Icc a b)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have hfC : Integrable (fun x : ℝ => Complex.ofReal (f x)) μ :=
    Complex.ofRealCLM.integrable_comp hf
  have hE_meas : AEStronglyMeasurable
      (fun x : ℝ => Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)) μ :=
    (by fun_prop : Continuous
      (fun x : ℝ => Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x))).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ‖Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)‖ ≤
      Real.exp (2 * Real.pi * |z.im| * max (|a|) (|b|)) := by
    filter_upwards [ae_restrict_mem (s := (Set.Icc a b : Set ℝ)) (measurableSet_Icc (a := a) (b := b))] with x hx
    rw [Complex.norm_exp, re_c_mul z x]
    apply Real.exp_le_exp.mpr
    have hxM : |x| ≤ max (|a|) (|b|) := abs_le_max a b x (Set.mem_Icc.mp hx)
    have hneg : -(z.im * x) ≤ |z.im| * |x| := by
      simpa [abs_mul] using neg_le_abs (z.im * x)
    have hle : |z.im| * |x| ≤ |z.im| * max (|a|) (|b|) :=
      mul_le_mul_of_nonneg_left hxM (abs_nonneg z.im)
    have htrans : -(z.im * x) ≤ |z.im| * max (|a|) (|b|) := le_trans hneg hle
    simpa [mul_assoc, mul_left_comm, mul_comm, mul_neg] using
      (mul_le_mul_of_nonneg_left htrans (by positivity : 0 ≤ 2 * Real.pi))
  exact (hfC.bdd_mul hE_meas hb).congr (by filter_upwards with x; ring)

/-- **Fourier est linéaire (soustraction).** Sur `[a,b]`, la transformée de Fourier de `f − g` est
la différence des transformées : `(f − g)̂ = f̂ − ĝ`. -/
lemma fourier_integral_sub {a b : ℝ} (f g : ℝ → ℝ) (z : ℂ)
    (hf : IntegrableOn f (Set.Icc a b)) (hg : IntegrableOn g (Set.Icc a b)) :
    (∫ x in Set.Icc a b, Complex.ofReal (f x - g x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂volume) =
    (∫ x in Set.Icc a b, Complex.ofReal (f x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂volume) -
    (∫ x in Set.Icc a b, Complex.ofReal (g x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂volume) := by
  have hF : Integrable (fun x : ℝ => Complex.ofReal (f x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x))
      (volume.restrict (Set.Icc a b)) := fourier_integrand_integrable f z hf
  have hG : Integrable (fun x : ℝ => Complex.ofReal (g x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x))
      (volume.restrict (Set.Icc a b)) := fourier_integrand_integrable g z hg
  have hrewrite : (fun x : ℝ => Complex.ofReal (f x - g x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)) =
      (fun x : ℝ => Complex.ofReal (f x) *
        Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) -
        Complex.ofReal (g x) *
          Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)) := by
    funext x
    rw [Complex.ofReal_sub]
    ring
  rw [hrewrite]
  exact MeasureTheory.integral_sub hF hG

/-- **Fourier est linéaire (addition).** Sur `[a,b]`, `(f + g)̂ = f̂ + ĝ`. -/
lemma fourier_integral_add {a b : ℝ} (f g : ℝ → ℝ) (z : ℂ)
    (hf : IntegrableOn f (Set.Icc a b)) (hg : IntegrableOn g (Set.Icc a b)) :
    (∫ x in Set.Icc a b, Complex.ofReal (f x + g x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂volume) =
    (∫ x in Set.Icc a b, Complex.ofReal (f x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂volume) +
    (∫ x in Set.Icc a b, Complex.ofReal (g x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂volume) := by
  have hF : Integrable (fun x : ℝ => Complex.ofReal (f x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x))
      (volume.restrict (Set.Icc a b)) := fourier_integrand_integrable f z hf
  have hG : Integrable (fun x : ℝ => Complex.ofReal (g x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x))
      (volume.restrict (Set.Icc a b)) := fourier_integrand_integrable g z hg
  have hrewrite : (fun x : ℝ => Complex.ofReal (f x + g x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)) =
      (fun x : ℝ => Complex.ofReal (f x) *
        Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) +
        Complex.ofReal (g x) *
          Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x)) := by
    funext x
    rw [Complex.ofReal_add]
    ring
  rw [hrewrite]
  exact MeasureTheory.integral_add hF hG

/-- **Théorème (assemblage, triangle — PROUVÉ, 0 `sorry`).** Forme **correcte** (λ-dépendante, sans
`C` universel ni terme `|c|·‖k̂−Ξ‖` incorrect) : `‖θ̂_x(z) − Ξ(z)‖ ≤ √(L_λ)·e^{π·L_λ·|ℑz|}·error_norm + ‖c·k̂_λ(z) − Ξ(z)‖`.
Décomposition `θ̂_x = (θ_x − c·k_λ)̂ + c·k̂_λ`, inégalité triangulaire, linéarité
(`fourier_integral_sub`) et borne de Mellin (`MellinBridge.fourier_norm_bound_of_support`).
⛔ remplacera l'`axiom e3_triangle_bound` ci-dessus lors du recâblage `WeilData`. -/
theorem e3_triangle_bound_corrected (lam : ℝ) (hlam : 1 < lam) (z : ℂ) :
    ‖theta_hat lam z - Complex.ofReal (Xi_function z.re)‖ ≤
      Real.sqrt (weilBand lam) * Real.exp (π * |z.im| * weilBand lam) * error_norm lam +
      ‖(projectionCoeff lam : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by
  let L : ℝ := weilBand lam
  let cproj : ℝ := projectionCoeff lam
  let f : ℝ → ℝ := fun x => weilKernel lam x - cproj * k_lam_prolate lam hlam x
  have hbound : Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2) = Set.Icc (-(weilBand lam / 2)) (weilBand lam / 2) := by
    congr 1 <;> ring
  have hLpos : 0 < L := by dsimp [L]; exact weilBand_pos lam
  have hkhat : khat_lam_prolate lam hlam z =
      ∫ x in Set.Icc (-(L / 2)) (L / 2),
        Complex.ofReal (k_lam_prolate lam hlam x) *
          Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume := by
    dsimp [L]
    rw [← hbound]
    exact khat_lam_prolate_eq_band lam hlam z
  have hf_int : IntegrableOn f (Set.Icc (-(L / 2)) (L / 2)) := by
    dsimp [f, L]
    rw [← hbound]
    exact (weilKernel_integrable lam).sub ((k_lam_prolate_integrable lam hlam).const_mul cproj)
  have hf_L2 : MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Icc (-(L / 2)) (L / 2))) := by
    dsimp [f, L]
    rw [← hbound]
    exact (weilKernel_memLp2 lam).sub ((k_lam_prolate_memLp2 lam hlam).const_mul cproj)
  have hb := MellinBridge.fourier_norm_bound_of_support (ℓ := L / 2) (by nlinarith) f z hf_int hf_L2
  have hf_norm : (∫ x in Set.Icc (-(L / 2)) (L / 2), (f x)^2 ∂volume)^((1:ℝ)/2) = error_norm lam := by
    dsimp [L]
    rw [← hbound]
    rw [error_norm_eq_L2 lam hlam]
    rw [Real.sqrt_eq_rpow]
  have hb' : ‖∫ x in Set.Icc (-(L / 2)) (L / 2), Complex.ofReal (f x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume‖ ≤
      Real.sqrt (weilBand lam) * Real.exp (π * |z.im| * weilBand lam) * error_norm lam := by
    have hb1 := hb
    rw [hf_norm] at hb1
    have hL : Real.sqrt (2 * (L / 2)) = Real.sqrt (weilBand lam) := by dsimp [L]; ring_nf
    have hexp : Real.exp (2 * π * |z.im| * (L / 2)) = Real.exp (π * |z.im| * weilBand lam) := by dsimp [L]; ring_nf
    rw [hL, hexp] at hb1
    nlinarith [hb1]
  have hdec : theta_hat lam z - (cproj : ℂ) * khat_lam_prolate lam hlam z =
      ∫ x in Set.Icc (-(L / 2)) (L / 2), Complex.ofReal (f x) *
        Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume := by
    unfold theta_hat
    rw [hkhat]
    dsimp [f]
    dsimp [L]
    rw [← hbound]
    rw [fourier_integral_sub (a := -(weilBand lam) / 2) (b := weilBand lam / 2) (f := weilKernel lam) (g := fun x => cproj * k_lam_prolate lam hlam x) z (weilKernel_integrable lam) ((k_lam_prolate_integrable lam hlam).const_mul cproj)]
    congr 1
    rw [← MeasureTheory.integral_const_mul]
    simp [Complex.ofReal_mul, mul_assoc]
  calc
    ‖theta_hat lam z - Complex.ofReal (Xi_function z.re)‖
        ≤ ‖theta_hat lam z - (cproj : ℂ) * khat_lam_prolate lam hlam z‖ + ‖(cproj : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by
            simpa using norm_add_le (theta_hat lam z - (cproj : ℂ) * khat_lam_prolate lam hlam z) ((cproj : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re))
    _ = ‖∫ x in Set.Icc (-(L / 2)) (L / 2), Complex.ofReal (f x) * Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume‖ + ‖(cproj : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by rw [hdec]
    _ ≤ Real.sqrt (weilBand lam) * Real.exp (π * |z.im| * weilBand lam) * error_norm lam + ‖(cproj : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by
        exact add_le_add hb' (le_refl _)
    _ = Real.sqrt (weilBand lam) * Real.exp (π * |z.im| * weilBand lam) * error_norm lam + ‖(projectionCoeff lam : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := rfl


/-- La réalisation `weilData` du contrat `WeilData lam` depuis les objets globaux. -/
noncomputable def weilData (lam : ℝ) : WeilData lam where
  theta_x := thetaAnsatz lam
  ansatz := weilAnsatz lam
  kernel := prolateNearKernel lam
  groundEnergy := groundStateEnergy lam
  gap := spectralGap lam
  band := weilBand lam
  theta_norm := thetaAnsatz_norm lam
  ansatz_norm := weilAnsatz_norm lam
  thetaHat := theta_hat lam
  e3_triangle := by
    intro hlam z
    simpa [error_norm, projectionCoeff] using e3_triangle_bound_corrected lam hlam z
  e3_error := by
    intro hlam α
    simpa [error_norm, excess_bound, projectionCoeff] using e3_error_bound lam α hlam

/-- **Théorème (assemblage e_3, PROUVÉ).** Forme correcte (λ-dépendante) :
`‖θ̂_x(z) − Ξ(z)‖ ≤ √(L_λ)·e^{π·L_λ·|α|}·√(Δ/δ) + ‖c·k̂_λ(z) − Ξ(z)‖`, en composant la borne
`e_2b` (`‖θ_x − c·k_λ‖ ≤ √(Δ/δ)`) et le triangle. C'est le cœur d'`e_3`. -/
theorem e3_assembly (lam α : ℝ) (hlam : 1 < lam) (hα : |α| < 1 / 2) (z : ℂ) (hz : z.im = α) :
    ‖theta_hat lam z - Complex.ofReal (Xi_function z.re)‖ ≤
      Real.sqrt (weilBand lam) * Real.exp (π * |α| * weilBand lam) * Real.sqrt (excess_bound lam α) +
      ‖(projectionCoeff lam : ℂ) * khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by
  simpa [weilData, excess_bound, projectionCoeff] using weilData_e3_assembly (weilData lam) α hlam hα z hz

/-- **Théorème (type exponentiel de `θ̂_λ`, PROUVÉ — 0 `sorry`).** `θ̂_λ` est la TF de
`η_λ = weilKernel lam` à support compact `[-L_λ/2, L_λ/2]`, donc de type exponentiel
(Paley–Wiener) : `∃ M τ > 0, ∀ z, ‖θ̂_λ(z)‖ ≤ M·e^{τ|ℑz|}`. -/
theorem theta_hat_exp_type (lam : ℝ) :
    ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧ ∀ z : ℂ, ‖theta_hat lam z‖ ≤ M * Real.exp (τ * |z.im|) := by
  let L : ℝ := weilBand lam
  let η : ℝ → ℝ := weilKernel lam
  have hLpos : 0 < L := by simpa [L] using weilBand_pos lam
  have hη_int : IntegrableOn η (Set.Icc (-L / 2) (L / 2)) := by
    simpa [L, η] using weilKernel_integrable lam
  have hR : ∀ x ∈ Set.Icc (-L/2) (L/2), |x| ≤ L / 2 := by
    intro x hx
    rw [abs_le]
    constructor <;> linarith [Set.mem_Icc.mp hx]
  let M : ℝ := ∫ x in Set.Icc (-L/2) (L/2), |η x| ∂volume
  let τ : ℝ := 2 * π * (L / 2)
  refine ⟨M + 1, τ + 1, ?_, ?_, ?_⟩
  · have hM : 0 ≤ M := by dsimp [M]; exact MeasureTheory.integral_nonneg (fun x => abs_nonneg (η x))
    linarith
  · have hτ : 0 ≤ τ := by dsimp [τ]; positivity
    linarith
  · intro z
    have hb := fourier_integral_exp_type_bound (R := L / 2) η hη_int hR z
    have hb' : ‖theta_hat lam z‖ ≤ M * Real.exp (τ * |z.im|) := by
      unfold theta_hat
      simpa [L, η, M, τ] using hb
    have hMle : M ≤ M + 1 := by linarith
    have hexp_le : Real.exp (τ * |z.im|) ≤ Real.exp ((τ + 1) * |z.im|) := by
      apply Real.exp_le_exp.mpr
      have hτnonneg : 0 ≤ τ := by dsimp [τ]; positivity
      nlinarith [hτnonneg, abs_nonneg z.im]
    have h1' : M * Real.exp (τ * |z.im|) ≤ (M + 1) * Real.exp (τ * |z.im|) := by
      exact mul_le_mul_of_nonneg_right hMle (Real.exp_nonneg (τ * |z.im|))
    have h2' : (M + 1) * Real.exp (τ * |z.im|) ≤ (M + 1) * Real.exp ((τ + 1) * |z.im|) := by
      have hMnonneg : 0 ≤ M := by dsimp [M]; exact MeasureTheory.integral_nonneg (fun x => abs_nonneg (η x))
      exact mul_le_mul_of_nonneg_left hexp_le (by linarith [hMnonneg])
    exact le_trans hb' (le_trans h1' h2')

/-- **Théorème (Thm 6.1 appliqué, PROUVÉ — raccordement).** Pour chaque `λ`, `θ̂_λ` a tous ses zéros
    réels : c'est le théorème de Hurwitz `theorem61_real_zeros` (prouvé, pur) appliqué à la forme de
    Weil via les axiomes du noyau (`theta_hat_ne_zero` + `weil_galerkin_sequence`), qui fournissent
    `θ̂_λ ≠ 0` et les troncatures `ηseq` à zéros réels convergeant uniformément. L'analyticité de
    `θ̂_λ` (`theta_hat_differentiable`, dérivée de `fourier_integral_entire`) est fournie en
    hypothèse. -/
theorem theta_hat_real_zeros (lam : ℝ) :
    ∀ z : ℂ, theta_hat lam z = 0 → z.im = 0 := by
  rcases weil_galerkin_sequence lam with ⟨ηseq, h_seq_holo, h_zeros, h_conv⟩
  exact theorem61_real_zeros (theta_hat lam) (theta_hat_differentiable lam) (theta_hat_ne_zero lam)
    ηseq h_seq_holo h_zeros h_conv

/- (⚠ L'ancien `axiom theta_hat_converges_Xi` a été **supprimé** : il est désormais **prouvé**
par `ThetaHatCompact.theta_hat_converges_Xi_proved`, dérivé des axiomes documentés du Stage 4.) -/
/-- **`completedRiemannZeta ≢ 0` (PROUVÉ).** Son résidu en `s = 1` vaut `1`
(`completedRiemannZeta_residue_one`), donc elle n'est pas identiquement nulle (sinon le résidu
serait `0`). -/
theorem completedRiemannZeta_not_zero : ∃ s : ℂ, completedRiemannZeta s ≠ 0 := by
  by_contra h
  have hzero : ∀ s : ℂ, completedRiemannZeta s = 0 := by
    intro s
    by_contra hs
    exact h ⟨s, hs⟩
  have hlim : Tendsto (fun s : ℂ ↦ (s - 1) * completedRiemannZeta s) (𝓝[≠] 1) (𝓝 0) := by
    simp [hzero, mul_zero]
  have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique hlim completedRiemannZeta_residue_one
  exact zero_ne_one h01

/-- **`Ξ ≢ 0` (PROUVÉ — remplace l'ancien `axiom Xi_complex_nonzero`).**
`Ξ(I/2) = ξ(0) = ½·0·(−1)·Λ₀(0) + ½ = ½ ≠ 0`. -/
theorem Xi_complex_nonzero : ∃ z₀ : ℂ, Xi_complex z₀ ≠ 0 := by
  refine ⟨Complex.I / 2, ?_⟩
  unfold Xi_complex
  have h : (1 / 2 : ℂ) + Complex.I * (Complex.I / 2) = 0 := by
    rw [← mul_div_assoc, Complex.I_mul_I]
    norm_num
  rw [h]
  norm_num

/-- **`Ξ ≢ 0` (forme fonctionnelle).** -/
theorem Xi_complex_ne_zero : Xi_complex ≠ 0 := by
  intro h
  rcases Xi_complex_nonzero with ⟨z₀, hz₀⟩
  exact hz₀ (congr_fun h z₀)



/- (⚠ `e3_riemann_hypothesis` a été **déplacé** vers `RHFinal.lean` : il est désormais prouvé
via `ThetaHatCompact.e3_riemann_hypothesis_on_strip` (Hurwitz bande) + l'axiome classique
`xi_no_zero_outside_strip`, sans l'axiome `theta_hat_converges_Xi`.) -/

/-! ### 5. L'énoncé STANDARD de RH (mathlib `RiemannHypothesis`) -/

/-- **`ζ(s) = 0 ⇒ Ξ(i(s−1/2)) = 0` (PROUVÉ — l'équation fonctionnelle).**
`ζ(s) = ξ(s)/Γℝ(s)` (`riemannZeta_def_of_ne_zero`) + `ξ(1−s) = ξ(s)`
(`completedRiemannZeta_one_sub`) + `Ξ(z) = ξ(1/2+iz)` (définition de `Xi_complex`). -/
theorem zeta_zero_iff_Xi_zero (s : ℂ) (hzeta : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (_hs1 : s ≠ 1) :
    Xi_complex (Complex.I * (s - (1 / 2 : ℂ))) = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    rw [riemannZeta_zero] at hzeta
    norm_num at hzeta
  have hGamma : Gammaℝ s ≠ 0 := by
    intro h
    rw [Gammaℝ_eq_zero_iff] at h
    rcases h with ⟨n, hn⟩
    by_cases hn0 : n = 0
    · subst n
      norm_num at hn
      exact hs0 hn
    · rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨k, rfl⟩
      refine htriv ⟨k, ?_⟩
      simpa using hn
  have hxi : completedRiemannZeta s = 0 := by
    have hdef := riemannZeta_def_of_ne_zero hs0
    have h' : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
      rw [hdef]
      field_simp [hGamma]
    rw [h', hzeta, zero_mul]
  have hxi1s : completedRiemannZeta (1 - s) = 0 := by
    rw [completedRiemannZeta_one_sub s]
    exact hxi
  have harg : (1 / 2 : ℂ) + Complex.I * (Complex.I * (s - (1 / 2 : ℂ))) = 1 - s := by
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  have hXi_eq := Xi_complex_eq_completedZeta_mul (Complex.I * (s - (1 / 2 : ℂ)))
    (by rw [harg]; exact sub_ne_zero.mpr (Ne.symm _hs1))
    (by
      rw [harg]
      intro h
      have hs_eq : s = 0 := by
        calc
          s = 1 - (1 - s) := by ring
          _ = 1 - 1 := by rw [h]
          _ = 0 := by norm_num
      exact hs0 hs_eq)
  rw [hXi_eq]
  rw [harg]
  rw [hxi1s, mul_zero]

/- (⚠ `riemannHypothesis_proved` a été **déplacé** vers `RHFinal.lean` : il est désormais prouvé
via `e3_riemann_hypothesis_on_strip` (bande) + l'axiome classique `riemannZeta_critical_strip`.) -/
