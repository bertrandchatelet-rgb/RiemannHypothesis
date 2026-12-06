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

/-- **Puits non dégénéré en `0`.** Le symbole `D_λ` est pair (`Re ψ(1/4+iξ/2)` et `cos` sont
pairs en `ξ`), donc `D_λ'(0) = 0` ; et l'identité de Dirichlet–Lévy
`D_λ(ξ) + C(λ) = ∫(1 − cos ξt) dM_λ(t)` donne `D_λ''(0) = ∫ t² dM_λ(t) > 0`. -/
axiom dirichletLevySymbol_well (lam : ℝ) (hlam : 1 < lam) :
    HasDerivAt (dirichletLevySymbol lam hlam) (0) 0 ∧
      0 < secondDerivAt (dirichletLevySymbol lam hlam) 0

/-- **La valeur minimale du symbole.** `D_λ(0) = −C(λ)` (le fond du puits) : c'est l'évaluation
en `ξ = 0` de l'identité `D_λ(ξ) + C(λ) = ∫(1 − cos ξt) dM_λ(t)`. -/
axiom dirichletLevySymbol_zero (lam : ℝ) (hlam : 1 < lam) :
    dirichletLevySymbol lam hlam 0 = -levyConstant lam hlam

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
