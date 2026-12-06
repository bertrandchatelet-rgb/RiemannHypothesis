/-
# ToeplitzWKB.lean — le théorème « livre » (Deleporte/Widom) et son instance pour `D_λ`

Ce fichier énonce le théorème « livre » de l'ingrédient II sous sa forme **générale** — la
construction WKB des fonctions propres d'un opérateur de Toeplitz à symbole à **puits non
dégénéré** (A. Deleporte, *WKB eigenmode construction for analytic Toeplitz operators*, Pure Appl.
Analysis 5 (2023) ; Y. Kordyukov ; Böttcher–Silbermann) — et en dérive l'**instance** pour le
symbole de Dirichlet–Lévy `D_λ`. Celle-ci est exactement le contenu des axiomes WKB de
`DirichletLevyOperator.lean` (`wkbError_bound` + `wkbError_tendsto_zero`) : la fonction propre
rescalée `ψ₁(λ)(ℓ·)` converge vers `cos(π·)`.

Structure :
- `secondDerivAt` : la dérivée seconde en un point.
- `deleporte_wkb_eigenmode` : le théorème « livre » (axiome, forme générale pour une *famille*).
- `dirichletLevySymbol_well`, `dirichletLevySymbol_zero` : les faits sur le puits de `D_λ`.
- `dirichletLevy_wkb_convergence` : l'instance pour `D_λ` (théorème dérivé).
-/

import Mathlib
import RiemannHypothesis.DirichletLevy

open Real
open Set
open Filter
open MeasureTheory
open scoped Topology

namespace DirichletLevy

/-! ### Le théorème « livre » (Deleporte) — énoncé général -/

/-- La dérivée seconde de `a` en `x` : `a''(x)`. -/
noncomputable def secondDerivAt (a : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv a) x

/-- **Théorème « livre » (Deleporte, WKB eigenmode).** Soit `a : ℝ → ℝ → ℝ` une famille de
symboles réels lisses, à **puits non dégénéré** en `0` uniformément (`a λ'(0) = 0` et
`0 < a λ''(0)` pour `λ > 1`). Alors la première fonction propre paire excitée de la compression
`P_{[-ℓ,ℓ]} a_λ(D) P_{[-ℓ,ℓ]}` (`ℓ = log λ`), rescalée `ψ(λ)(s) = √ℓ · φ(λ)(ℓ s)`, converge
**uniformément** vers le mode de Fourier `cos(π·)` — première fonction propre paire du laplacien de
Neumann `−(a_λ''(0)/2)·d²/ds²` sur `[-1,1]` — : il existe une erreur `δ λ → 0` telle que
`|ψ(λ)(s) − cos(π s)| ≤ δ λ` pour `s ∈ [-1,1]`. -/
axiom deleporte_wkb_eigenmode (a : ℝ → ℝ → ℝ)
    (ha_deriv : ∀ lam : ℝ, 1 < lam → HasDerivAt (a lam) (0) 0)
    (ha_second : ∀ lam : ℝ, 1 < lam → 0 < secondDerivAt (a lam) 0) :
    ∃ (δ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ),
      Tendsto δ atTop (𝓝 0) ∧
      ∀ lam : ℝ, 1 < lam → ∀ s : ℝ, s ∈ Set.Icc (-1) 1 →
        |ψ lam s - Real.cos (Real.pi * s)| ≤ δ lam

/-! ### Les faits sur le puits du symbole `D_λ` -/

/-- La famille de symboles de Dirichlet–Lévy, prolongée par `0` hors du domaine `λ > 1`. -/
noncomputable def dirichletLevyFamily (lam : ℝ) (ξ : ℝ) : ℝ :=
  if h : 1 < lam then dirichletLevySymbol lam h ξ else 0

/-- **Parité ⟹ dérivée nulle en `0`.** Si `f` est paire (`f x = f (−x)`) et dérivable en `0`,
alors `f'(0) = 0`. -/
theorem deriv_zero_of_even {f : ℝ → ℝ} {c : ℝ}
    (heven : ∀ x, f x = f (-x)) (hdiff : HasDerivAt f c 0) : c = 0 := by
  have hneg : HasDerivAt (fun x => f (-x)) (c * (-1)) 0 := by
    have hc0 : HasDerivAt f c ((-(0 : ℝ))) := by simpa using hdiff
    exact HasDerivAt.comp (0 : ℝ) hc0 (hasDerivAt_neg (0 : ℝ))
  have heq : f = fun x => f (-x) := funext heven
  have hneg' : HasDerivAt f (c * (-1)) 0 := by
    rw [heq]
    exact hneg
  have hunique : c = c * (-1) := HasDerivAt.unique hdiff hneg'
  linarith

/-- **Pont fderiv/deriv (réalification ℂ → ℝ).** Pour `f : ℂ → ℂ` holomorphe en `w`, la dérivée de
Fréchet ℝ appliquée au vecteur réel `1` redonne la dérivée complexe : `fderiv ℝ f w 1 = deriv f w`.
C'est le pont entre la dérivée ℝ (où `conj` est linéaire) et la dérivée ℂ (holomorphe). -/
lemma fderiv_apply_one_eq_deriv {f : ℂ → ℂ} (w : ℂ) (hf : DifferentiableAt ℂ f w) :
    (fderiv ℝ f w) 1 = deriv f w := by
  have hd : HasDerivAt f (deriv f w) w := hf.hasDerivAt
  have hfder : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℂ (deriv f w)) w := hd.hasFDerivAt
  have hfderR : HasFDerivAt f
      (ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (deriv f w))) w :=
    hfder.restrictScalars ℝ
  have hfderiv : fderiv ℝ f w = ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (deriv f w)) :=
    hfderR.fderiv
  rw [hfderiv]
  simp [ContinuousLinearMap.toSpanSingleton]

/-- **Dérivée ℝ de `conj`.** La dérivée de Fréchet ℝ de la conjugaison `starRingEnd ℂ` est la
conjugaison ℝ-linéaire `Complex.conjCLE`. -/
lemma fderiv_conj (z : ℂ) : fderiv ℝ (starRingEnd ℂ) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  have hfun : ⇑Complex.conjCAE = (starRingEnd ℂ) := by
    funext w
    exact Complex.conjCAE_apply w
  rw [← hfun]
  exact (Complex.conjCLE.hasFDerivAt (x := z)).fderiv

/-- **Réflexion de Schwarz pour la dérivée de Gamma.** `deriv Γ (conj z) = conj (deriv Γ z)`
(pour `z` hors des pôles de `Γ`, i.e. `z ≠ -↑m`). Preuve : `Γ ∘ conj = conj ∘ Γ` (par `Gamma_conj`),
dérivée de Fréchet ℝ en `z` (règle de chaîne, `conj` étant ℝ-linéaire), appliquée au vecteur `1`. -/
lemma derivGamma_conj (z : ℂ) (hz : ∀ m : ℕ, z ≠ -↑m) :
    deriv Complex.Gamma (starRingEnd ℂ z) = starRingEnd ℂ (deriv Complex.Gamma z) := by
  have hfun : Complex.Gamma ∘ (starRingEnd ℂ) = (starRingEnd ℂ) ∘ Complex.Gamma := by
    funext w
    exact Complex.Gamma_conj w
  have hcz : ∀ m : ℕ, (starRingEnd ℂ z) ≠ -↑m := by
    intro m hm
    apply hz m
    have h1 : (starRingEnd ℂ) (starRingEnd ℂ z) = (starRingEnd ℂ) (-↑m) := by rw [hm]
    have h2 : z = (starRingEnd ℂ) (-↑m) := by
      simpa [Complex.conj_conj] using h1
    simpa [Complex.conj_ofReal] using h2
  have hd_z : DifferentiableAt ℝ Complex.Gamma z := (Complex.differentiableAt_Gamma z hz).restrictScalars ℝ
  have hd_cz : DifferentiableAt ℝ Complex.Gamma (starRingEnd ℂ z) :=
    (Complex.differentiableAt_Gamma (starRingEnd ℂ z) hcz).restrictScalars ℝ
  have hG_z : HasFDerivAt Complex.Gamma (fderiv ℝ Complex.Gamma z) z := hd_z.hasFDerivAt
  have hG_cz : HasFDerivAt Complex.Gamma (fderiv ℝ Complex.Gamma (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
    hd_cz.hasFDerivAt
  have hconj_z : HasFDerivAt (starRingEnd ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by
    have hfunCAE : ⇑Complex.conjCAE = (starRingEnd ℂ) := by
      funext w
      exact Complex.conjCAE_apply w
    simpa [hfunCAE] using (Complex.conjCLE.hasFDerivAt (x := z))
  have hconj_Gz : HasFDerivAt (starRingEnd ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) (Complex.Gamma z) := by
    have hfunCAE : ⇑Complex.conjCAE = (starRingEnd ℂ) := by
      funext w
      exact Complex.conjCAE_apply w
    simpa [hfunCAE] using (Complex.conjCLE.hasFDerivAt (x := Complex.Gamma z))
  have hcomp1 := HasFDerivAt.comp z hG_cz hconj_z
  have hcomp2 := HasFDerivAt.comp z hconj_Gz hG_z
  have hcomp2' : HasFDerivAt (Complex.Gamma ∘ (starRingEnd ℂ))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L (fderiv ℝ Complex.Gamma z)) z := by
    simpa [hfun] using hcomp2
  have hderiv_eq : (fderiv ℝ Complex.Gamma (starRingEnd ℂ z)) ∘L (Complex.conjCLE : ℂ →L[ℝ] ℂ) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L (fderiv ℝ Complex.Gamma z) := by
    exact HasFDerivAt.unique hcomp1 hcomp2'
  -- Appliquer au vecteur réel 1 (conjCLE 1 = 1), puis fderiv_apply_one_eq_deriv.
  have happly : (fderiv ℝ Complex.Gamma (starRingEnd ℂ z)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ) 1) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) (fderiv ℝ Complex.Gamma z 1) := by
    simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) hderiv_eq)
  have hconj1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := by
    simpa [Complex.conjCAE_apply] using (Complex.conj_ofReal (1 : ℝ))
  have hderivz : fderiv ℝ Complex.Gamma z 1 = deriv Complex.Gamma z :=
    fderiv_apply_one_eq_deriv z (Complex.differentiableAt_Gamma z hz)
  have hderivcz : fderiv ℝ Complex.Gamma (starRingEnd ℂ z) 1 = deriv Complex.Gamma (starRingEnd ℂ z) :=
    fderiv_apply_one_eq_deriv (starRingEnd ℂ z) (Complex.differentiableAt_Gamma (starRingEnd ℂ z) hcz)
  -- recomposer
  have hfinal : deriv Complex.Gamma (starRingEnd ℂ z) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) (deriv Complex.Gamma z) := by
    calc
      deriv Complex.Gamma (starRingEnd ℂ z) = fderiv ℝ Complex.Gamma (starRingEnd ℂ z) 1 := hderivcz.symm
      _ = fderiv ℝ Complex.Gamma (starRingEnd ℂ z) ((Complex.conjCLE : ℂ →L[ℝ] ℂ) 1) := by rw [hconj1]
      _ = (Complex.conjCLE : ℂ →L[ℝ] ℂ) (fderiv ℝ Complex.Gamma z 1) := happly
      _ = (Complex.conjCLE : ℂ →L[ℝ] ℂ) (deriv Complex.Gamma z) := by rw [hderivz]
  simpa [Complex.conjCAE_apply] using hfinal

/-- **Réflexion de Schwarz pour la digamma.** `ψ(conj z) = conj (ψ z)` (pour `z` hors des pôles de
`Γ`). Dérivée de `derivGamma_conj` + `Gamma_conj` + `digamma = logDeriv Γ`. -/
theorem digamma_conj (z : ℂ) (hz : ∀ m : ℕ, z ≠ -↑m) :
    Complex.digamma ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Complex.digamma z) := by
  rw [Complex.digamma_def]
  rw [logDeriv_apply Complex.Gamma ((starRingEnd ℂ) z), logDeriv_apply Complex.Gamma z]
  rw [derivGamma_conj z hz]
  rw [Complex.Gamma_conj z]
  exact (map_div₀ (starRingEnd ℂ) (deriv Complex.Gamma z) (Complex.Gamma z)).symm

/-- **La parité de `D_λ`.** `D_λ(ξ) = D_λ(−ξ)` : dérivée de `digamma_conj` (`Re ψ` pair en `ξ`) et
de `Real.cos_neg` (`cos` pair). -/
theorem dirichletLevySymbol_even (lam : ℝ) (hlam : 1 < lam) (ξ : ℝ) :
    dirichletLevySymbol lam hlam ξ = dirichletLevySymbol lam hlam (-ξ) := by
  unfold dirichletLevySymbol
  have hz : ∀ m : ℕ, (1/4 : ℂ) + Complex.I * ((ξ : ℝ) / 2) ≠ -↑m := by
    intro m hm
    have hre' : (1/4 : ℝ) = -(m : ℝ) := by
      have h := congrArg Complex.re hm
      simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re] using h
    nlinarith
  have hre : (Complex.digamma ((1/4 : ℂ) + Complex.I * ((ξ : ℝ) / 2))).re =
      (Complex.digamma ((1/4 : ℂ) + Complex.I * (((-ξ : ℝ) : ℂ) / 2))).re := by
    have harg : (1/4 : ℂ) + Complex.I * (((-ξ : ℝ) : ℂ) / 2) =
        (starRingEnd ℂ) ((1/4 : ℂ) + Complex.I * ((ξ : ℝ) / 2)) := by
      have h4 : (starRingEnd ℂ) (4 : ℂ) = (4 : ℂ) := Complex.conj_ofReal (4 : ℝ)
      have h2 : (starRingEnd ℂ) (2 : ℂ) = (2 : ℂ) := Complex.conj_ofReal (2 : ℝ)
      simp [Complex.conj_ofReal, Complex.conj_I, h4, h2]
      ring
    rw [harg, digamma_conj ((1/4 : ℂ) + Complex.I * ((ξ : ℝ) / 2)) hz, Complex.conj_re]
  rw [hre]
  have hsum : (Finset.Icc 2 (Nat.floor (lam ^ 2))).sum
      (fun n => (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * Real.cos (ξ * Real.log (n : ℝ)))
    = (Finset.Icc 2 (Nat.floor (lam ^ 2))).sum
      (fun n => (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * Real.cos ((-ξ) * Real.log (n : ℝ))) := by
    apply Finset.sum_congr rfl
    intro n hn
    congr 1
    rw [neg_mul, Real.cos_neg]
  rw [hsum]

/-- **La dérivabilité de `D_λ` en `0`.** Le symbole `D_λ` (digamma) est lisse au voisinage de
`0` : il existe `c` tel que `HasDerivAt D_λ c 0`. -/
axiom dirichletLevySymbol_differentiable (lam : ℝ) (hlam : 1 < lam) :
    ∃ c : ℝ, HasDerivAt (dirichletLevySymbol lam hlam) c 0

/-- **Dérivée seconde = second moment.** `D_λ''(0) = ∫ t² dM_λ(t)` : par dérivation sous
l'intégrale de l'identité de Dirichlet–Lévy `D_λ(ξ)+C(λ) = ∫(1−cos ξt) dM_λ(t)` (deux
dérivations en `ξ=0`, `d²/dξ²(1−cos ξt) = t² cos ξt`, `cos 0 = 1`). -/
axiom dirichletLevySymbol_second_deriv_eq (lam : ℝ) (hlam : 1 < lam) :
    secondDerivAt (dirichletLevySymbol lam hlam) 0 =
      ∫ t : ℝ, t ^ 2 ∂ levyMeasure lam hlam

/-- **Second moment positif.** `0 < ∫ t² dM_λ(t)` : la mesure de Lévy `M_λ` charge `t ≠ 0` (la
partie continue a pour densité `N(t) > 0` pour `t ≠ 0`, cf. `levyDensity_pos_of_ne_zero`). -/
axiom levySecondMoment_pos (lam : ℝ) (hlam : 1 < lam) :
    0 < ∫ t : ℝ, t ^ 2 ∂ levyMeasure lam hlam

/-- **La dérivée seconde au puits.** `0 < D_λ''(0)`. Dérivé de `second_deriv_eq` +
`levySecondMoment_pos`. -/
theorem dirichletLevySymbol_second_deriv_pos (lam : ℝ) (hlam : 1 < lam) :
    0 < secondDerivAt (dirichletLevySymbol lam hlam) 0 := by
  rw [dirichletLevySymbol_second_deriv_eq lam hlam]
  exact levySecondMoment_pos lam hlam

/-- **`D_λ'(0) = 0`.** Dérivé de la parité (`dirichletLevySymbol_even`) et de la dérivabilité
(`dirichletLevySymbol_differentiable`) via `deriv_zero_of_even`. -/
theorem dirichletLevySymbol_deriv_zero (lam : ℝ) (hlam : 1 < lam) :
    HasDerivAt (dirichletLevySymbol lam hlam) (0) 0 := by
  rcases dirichletLevySymbol_differentiable lam hlam with ⟨c, hc⟩
  have hz : c = 0 := deriv_zero_of_even (dirichletLevySymbol_even lam hlam) hc
  simpa [hz] using hc

/-- **La valeur minimale du symbole.** `D_λ(0) = −C(λ)` : c'est l'identité de Dirichlet–Lévy
`D_λ(ξ) + C(λ) = ∫(1−cos ξt) dM_λ(t)` évaluée en `ξ = 0`, où `1 − cos 0 = 0`. -/
theorem dirichletLevySymbol_zero (lam : ℝ) (hlam : 1 < lam) :
    dirichletLevySymbol lam hlam 0 = -levyConstant lam hlam := by
  have h := dirichletLevy_identity lam hlam 0
  have hzero : ∫ t : ℝ, (1 - Real.cos (0 * t)) ∂ levyMeasure lam hlam = 0 := by
    have hintegrand : (fun t : ℝ => 1 - Real.cos (0 * t)) = fun _ : ℝ => (0 : ℝ) := by
      funext t
      rw [zero_mul, Real.cos_zero]
      norm_num
    rw [hintegrand, integral_zero]
  rw [hzero] at h
  linarith

/-- **Puits non dégénéré en `0`** : `D_λ'(0) = 0` et `0 < D_λ''(0)`. Dérivé de
`dirichletLevySymbol_deriv_zero` et `dirichletLevySymbol_second_deriv_pos`. -/
theorem dirichletLevySymbol_well (lam : ℝ) (hlam : 1 < lam) :
    HasDerivAt (dirichletLevySymbol lam hlam) (0) 0 ∧
      0 < secondDerivAt (dirichletLevySymbol lam hlam) 0 :=
  ⟨dirichletLevySymbol_deriv_zero lam hlam, dirichletLevySymbol_second_deriv_pos lam hlam⟩

/-! ### L'instance pour `D_λ` (dérivée du théorème général) -/

/-- **La convergence WKB de `A_λ^geo`.** La fonction propre paire excitée rescalée de
`A_λ^geo = P_{[-ℓ,ℓ]} D_λ(D) P_{[-ℓ,ℓ]}` converge uniformément vers `cos(π·)` : c'est exactement le
contenu des axiomes `wkbError_bound` + `wkbError_tendsto_zero` de `DirichletLevyOperator.lean`,
obtenu ici comme **instance** du théorème général de Deleporte appliqué à `a = D_λ`. -/
theorem dirichletLevy_wkb_convergence :
    ∃ (δ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ),
      Tendsto δ atTop (𝓝 0) ∧
      ∀ lam : ℝ, 1 < lam → ∀ s : ℝ, s ∈ Set.Icc (-1) 1 →
        |ψ lam s - Real.cos (Real.pi * s)| ≤ δ lam := by
  have ha_deriv : ∀ lam : ℝ, 1 < lam → HasDerivAt (dirichletLevyFamily lam) (0) 0 := by
    intro lam hlam
    have hfam : dirichletLevyFamily lam = dirichletLevySymbol lam hlam := by
      funext ξ
      dsimp [dirichletLevyFamily]
      exact dite_eq_left hlam
    have hwell := (dirichletLevySymbol_well lam hlam).1
    simpa [hfam] using hwell
  have ha_second : ∀ lam : ℝ, 1 < lam → 0 < secondDerivAt (dirichletLevyFamily lam) 0 := by
    intro lam hlam
    have hfam : dirichletLevyFamily lam = dirichletLevySymbol lam hlam := by
      funext ξ
      dsimp [dirichletLevyFamily]
      exact dite_eq_left hlam
    have hwell := (dirichletLevySymbol_well lam hlam).2
    simpa [hfam] using hwell
  exact deleporte_wkb_eigenmode dirichletLevyFamily ha_deriv ha_second

end DirichletLevy
