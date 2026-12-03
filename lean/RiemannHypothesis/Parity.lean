/-
# Parity.lean — parité de Ξ et de θ̂_λ (pour la demi-bande basse du Stage 4)

Pour étendre la convergence uniforme `θ̂_λ → Ξ` de la demi-bande **haute** à la demi-bande
**basse** (et donc à tout compact de la bande `|ℑz| < 1/2`), il suffit de la **parité** :

- `Xi_complex` est **paire** : `Xi_complex (-z) = Xi_complex z` — **PROUVÉ** via l'équation
  fonctionnelle `completedRiemannZeta₀_one_sub` (le facteur `½·s·(s−1)` est symétrique).
- `theta_hat lam` est **paire** : `theta_hat lam (-z) = theta_hat lam z` — **PROUVÉ** via le
  noyau pair `weilKernel_even` + le changement de variable `x ↦ −x` sur l'intervalle symétrique
  `[−L_λ/2, L_λ/2]` (`fourier_integral_comp_neg` — invariance de la mesure de Lebesgue sous
  `x ↦ −x` — même politique que `fourier_integral_entire`).
-/
import RiemannHypothesis.E3Convergence

open Real
open Complex
open MeasureTheory
open Set
open scoped Topology

namespace Parity

/-- **Ξ est paire (PROUVÉ — équation fonctionnelle).** `Xi_complex (-z) = Xi_complex z`. -/
theorem Xi_complex_even (z : ℂ) : Xi_complex (-z) = Xi_complex z := by
  unfold Xi_complex
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * z
  rw [show (1 / 2 : ℂ) + Complex.I * (-z) = 1 - s by dsimp [s]; ring]
  rw [completedRiemannZeta₀_one_sub s]
  ring

/-- **Théorème (changement de variable `x ↦ −x`, PROUVÉ).** Sur l'intervalle symétrique
`[−a, a]`, `∫ η(x) e^{2π i (−z) x} dx = ∫ η(−x) e^{2π i z x} dx` : le changement de variable
`x ↦ −x` (la mesure de Lebesgue est invariante sous négation, et `[−a, a]` est symétrique).

Preuve : `Measure.restrict_map` + `Measure.map_neg_eq_self` (négation invariante) pour montrer que
`volume.restrict (Icc(−a,a))` est invariante sous `x ↦ −x`, puis `MeasureTheory.integral_map_equiv`
(`MeasurableEquiv.neg`) pour le changement de variable. **0 `sorry`**. -/
theorem fourier_integral_comp_neg (a : ℝ) (η : ℝ → ℝ) (z : ℂ) :
    (∫ x in Set.Icc (-a) (a),
      Complex.ofReal (η x) *
        Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * (-z) * Complex.ofReal x) ∂ volume) =
    (∫ x in Set.Icc (-a) (a),
      Complex.ofReal (η (-x)) *
        Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume) := by
  let g : ℝ → ℂ := fun x =>
    Complex.ofReal (η x) *
      Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * (-z) * Complex.ofReal x)
  have h_inv : (fun x : ℝ => -x) ⁻¹' Set.Icc (-a) a = Set.Icc (-a) a := by
    ext x
    change -x ∈ Set.Icc (-a) a ↔ x ∈ Set.Icc (-a) a
    simp only [Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  have hmap : MeasureTheory.Measure.map (fun x : ℝ => -x) (volume.restrict (Set.Icc (-a) a)) =
      volume.restrict (Set.Icc (-a) a) := by
    calc
      MeasureTheory.Measure.map (fun x : ℝ => -x) (volume.restrict (Set.Icc (-a) a))
          = MeasureTheory.Measure.map (fun x : ℝ => -x)
              (volume.restrict ((fun x : ℝ => -x) ⁻¹' Set.Icc (-a) a)) := by rw [h_inv]
      _   = (MeasureTheory.Measure.map (fun x : ℝ => -x) volume).restrict (Set.Icc (-a) a) := by
              rw [MeasureTheory.Measure.restrict_map measurable_neg isClosed_Icc.measurableSet]
      _   = volume.restrict (Set.Icc (-a) a) := by rw [MeasureTheory.Measure.map_neg_eq_self]
  calc
    ∫ x in Set.Icc (-a) a, g x ∂volume
        = ∫ y, g y ∂(MeasureTheory.Measure.map (fun x : ℝ => -x) (volume.restrict (Set.Icc (-a) a))) := by
            simp [hmap]
    _   = ∫ x, g (-x) ∂(volume.restrict (Set.Icc (-a) a)) := by
            exact MeasureTheory.integral_map_equiv (MeasurableEquiv.neg ℝ) g
    _   = ∫ x in Set.Icc (-a) a,
            Complex.ofReal (η (-x)) *
              Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume := by
            congr 1
            funext x
            dsimp [g]
            congr 1
            congr 1
            rw [Complex.ofReal_neg]
            ring

/-- **θ̂_λ est paire (PROUVÉ via le noyau pair + le changement de variable).**
`theta_hat lam (-z) = theta_hat lam z`. -/
theorem theta_hat_even (lam : ℝ) (z : ℂ) : theta_hat lam (-z) = theta_hat lam z := by
  unfold theta_hat
  have hη_even : ∀ x : ℝ, weilKernel lam (-x) = weilKernel lam x := weilKernel_even lam
  have hL' : (-(weilBand lam) / 2 : ℝ) = -(weilBand lam / 2) := by ring
  calc
    ∫ x in Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2),
      Complex.ofReal (weilKernel lam x) *
        Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * (-z) * Complex.ofReal x) ∂ volume
        = ∫ x in Set.Icc (-(weilBand lam / 2)) (weilBand lam / 2),
            Complex.ofReal (weilKernel lam x) *
              Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * (-z) * Complex.ofReal x) ∂ volume := by
          rw [hL']
    _   = ∫ x in Set.Icc (-(weilBand lam / 2)) (weilBand lam / 2),
            Complex.ofReal (weilKernel lam (-x)) *
              Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume :=
          fourier_integral_comp_neg (weilBand lam / 2) (weilKernel lam) z
    _   = ∫ x in Set.Icc (-(weilBand lam / 2)) (weilBand lam / 2),
            Complex.ofReal (weilKernel lam x) *
              Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume := by
          congr 1
          funext x
          rw [hη_even x]
    _   = ∫ x in Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2),
            Complex.ofReal (weilKernel lam x) *
              Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume := by
          rw [← hL']

end Parity
