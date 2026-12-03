/-
# XiDiagnostic.lean — historique : bug `Xi_function` (corrigé)

`Xi_function` (dans `ZetaFunction.lean`) a d'abord été codée avec le `deriv`
portant sur **tout** l'intégrande, facteur `cos` compris :

    integrand x = (x^{3/2} ψ'(x)) · x^{-1/4} · cos(½ t log x)
    Xi_function t = 4 ∫₁^∞ deriv integrand x                -- ancienne version (buggée)

Comme `∫₁^∞ (F)' = F(∞) − F(1) = −ψ'(1)`, cette version **s'effondrait en la
constante `−4 ψ'(1)`**, indépendante de `t`. Ce module en donnait la preuve
(`Xi_function_eq_const`). Cette constance rendait **faux** les énoncés
`fact62_Xi_is_Fourier_of_riemannPhi` et `Xi_complex_agrees` (identités avec la ξ
complétée, qui n'est pas constante).

La définition a été **corrigée** : le `deriv` porte désormais uniquement sur
`x^{3/2} ψ'(x)`, conformément à la formule de Riemann (1859) :

    Xi_function t = 4 ∫₁^∞ (d/dx (x^{3/2} ψ'(x))) · x^{-1/4} · cos(½ t log x) dx

L'ancienne preuve de constance n'est plus valide et a été retirée. Ce module ne
conserve qu'un lemme de définition (l'intégrande nommée), utile pour raisonner
sur `Xi_function`.
-/
import RiemannHypothesis.ZetaFunction

open MeasureTheory

namespace XiDiag

/-- L'intégrande (corrigée) de `Xi_function` : le `deriv` porte sur `x^{3/2} ψ'(x)`
seul, et le facteur `cos(½ t log x)` reste à l'extérieur. -/
noncomputable def xiInt (t : ℝ) (x : ℝ) : ℝ :=
  deriv (fun y : ℝ => y ^ (3 / 2 : ℝ) * deriv thetaFunction y) x
    / x ^ (1 / 4 : ℝ) * Real.cos ((1 / 2 : ℝ) * t * Real.log x)

/-- `Xi_function t` est définitionnellement `4` fois l'intégrale de `xiInt t`. -/
lemma Xi_function_eq_integral (t : ℝ) :
    Xi_function t = 4 * ∫ x in Set.Ioi 1, xiInt t x := by
  unfold Xi_function
  rfl

end XiDiag
