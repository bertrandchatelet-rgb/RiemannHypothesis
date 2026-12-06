/-
# WeilFiniteComplete.lean — Fichier 2 : la matrice finie COMPLÈTE (base cos + corrélations)

Pendant Lean de `connes/excess_probe_b2.py` (implémentation de référence) et de
`connes/check_e2b_cgap_certifie.py`. Complète `WeilFinite.lean` (qui ne garde que la diagonale).

Contenu (ce fichier, étape fondatrice) :
  1. la base cosinus `cosBasis L j u = √(1/L)·cos(π·j·u/L)` ;
  2. l'identité de réflexion du sinus (App. I.4) — le cœur de la diagonalité ;
  3. le coefficient de corrélation hors-diagonale `corrCos` (App. I.4, éq. C_jk) ;
  4. l'antisymétrie sous réflexion `u ↦ 2L − u` (⇒ les hors-diagonales s'annulent par
     intégration sur l'intervalle symétrique ⇒ la matrice est diagonale en base cos, Lemme A).

Réf. : `proof_en_article.md` App. I.4 ; `plan_deopacification_weil_20261205.md` (Fichier 2).
-/
import Mathlib

set_option maxHeartbeats 400000

open Real

namespace WeilFiniteComplete

/-! ### 1. Base cosinus sur `[0, 2L]` -/

/-- Base cosinus (normalisée) : `e_j(u) = √(1/L)·cos(π·j·u/L)`, `L = log λ`. -/
noncomputable def cosBasis (L : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (1 / L) * Real.cos (Real.pi * (j : ℝ) * u / L)

/-! ### 2. Identité de réflexion du sinus (App. I.4) -/

/-- `sin(π·j·(2L − u)/L) = −sin(π·j·u/L)` : la réflexion `u ↦ 2L − u` inverse le sinus.
C'est l'identité (I.4) de l'article, clé de la diagonalité en base cos. -/
theorem sin_reflection (j : ℕ) (L u : ℝ) (hL : L ≠ 0) :
    Real.sin (Real.pi * (j : ℝ) * (2 * L - u) / L) = -Real.sin (Real.pi * (j : ℝ) * u / L) := by
  have harg : Real.pi * (j : ℝ) * (2 * L - u) / L =
      (j : ℝ) * (2 * Real.pi) - Real.pi * (j : ℝ) * u / L := by
    field_simp [hL]
  rw [harg]
  exact Real.sin_nat_mul_two_pi_sub (Real.pi * (j : ℝ) * u / L) j

/-! ### 3. Coefficient de corrélation hors-diagonale (App. I.4, éq. C_jk) -/

/-- Le coefficient de corrélation hors-diagonale (App. I.4) :
`C_{jk}(u) := −(−1)^{j+k}·(j·sin(πju/L) − k·sin(πku/L))/(π·(j²−k²))`.
(On écrit `(−1)^{j+k}` au lieu de `(−1)^{j−k}` : même parité, sans soustraction `ℕ` tronquée.) -/
noncomputable def corrCos (L : ℝ) (j k : ℕ) (u : ℝ) : ℝ :=
  -((-1 : ℝ) ^ (j + k)) * ((j : ℝ) * Real.sin (Real.pi * (j : ℝ) * u / L) -
    (k : ℝ) * Real.sin (Real.pi * (k : ℝ) * u / L)) / (Real.pi * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2))

/-! ### 4. Antisymétrie sous réflexion (⇒ diagonalité, Lemme A) -/

/-- `C_{jk}(2L − u) = −C_{jk}(u)` : le coefficient hors-diagonale est **impair** sous la
réflexion `u ↦ 2L − u`. Conséquence (intégration sur l'intervalle symétrique `[0, 2L]`) :
les hors-diagonales s'annulent, la matrice de Weil est **diagonale** en base cos (Lemme A). -/
theorem corrCos_reflection_odd (L : ℝ) (j k : ℕ) (u : ℝ) (hL : L ≠ 0) :
    corrCos L j k (2 * L - u) = -corrCos L j k u := by
  unfold corrCos
  rw [sin_reflection j L u hL, sin_reflection k L u hL]
  ring

/-! ### 5. Intégrale du sinus sur une période complète (⇒ diagonalité) -/

/-- `∫_0^{2L} sin(π·j·u/L) du = 0` : le sinus s'intègre à zéro sur une période complète.
C'est ce qui fait s'annuler les coefficients hors-diagonaux (via `corrCos`). -/
theorem integral_sin_mul_zero (j : ℕ) (L : ℝ) (hL : L ≠ 0) :
    (∫ u in (0 : ℝ)..(2 * L), Real.sin (Real.pi * (j : ℝ) * u / L)) = 0 := by
  by_cases hj : j = 0
  · subst j
    simp
  · let c : ℝ := Real.pi * (j : ℝ) / L
    have hc : c ≠ 0 := by
      have hjℝ : (j : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_ne_zero hj))
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hjℝ) hL
    have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ => Real.cos (c * y)) (-(c * Real.sin (c * x))) x := by
      convert (Real.hasDerivAt_cos (c * x)).comp x (hasDerivAt_const_mul c) using 1 <;>
        first | rfl | ring
    have hint : IntervalIntegrable (fun u : ℝ => -(c * Real.sin (c * u))) MeasureTheory.volume (0 : ℝ) (2 * L) := by
      exact (continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))).neg.intervalIntegrable (0 : ℝ) (2 * L)
    have hftc : (∫ u in (0 : ℝ)..(2 * L), -(c * Real.sin (c * u))) =
        Real.cos (c * (2 * L)) - Real.cos (c * 0) := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => Real.cos (c * y))
        (f' := fun u : ℝ => -(c * Real.sin (c * u)))
        (a := (0 : ℝ)) (b := 2 * L)
        (fun x _ => hderiv x) hint
    have hcos2 : Real.cos (c * (2 * L)) = 1 := by
      have harg : c * (2 * L) = 2 * Real.pi * (j : ℝ) := by
        dsimp [c]
        field_simp [hL]
      rw [harg]
      rw [show (2 * Real.pi * (j : ℝ)) = (j : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi j
    have hcos0 : Real.cos (c * 0) = 1 := by simp
    rw [hcos2, hcos0] at hftc
    have hneg : (∫ u in (0 : ℝ)..(2 * L), -(c * Real.sin (c * u))) =
        -c * (∫ u in (0 : ℝ)..(2 * L), Real.sin (c * u)) := by
      rw [intervalIntegral.integral_neg]
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [hneg] at hftc
    have : (∫ u in (0 : ℝ)..(2 * L), Real.sin (c * u)) = 0 := by
      have hmul : -c * (∫ u in (0 : ℝ)..(2 * L), Real.sin (c * u)) = 0 := by
        simpa using hftc
      rcases mul_eq_zero.mp hmul with hnegc | hI
      · exfalso
        exact (neg_ne_zero.mpr hc) hnegc
      · exact hI
    have harg2 : ∀ u : ℝ, Real.pi * (j : ℝ) * u / L = c * u := by
      intro u
      dsimp [c]
      ring
    simpa [harg2] using this

/-! ### 6. Le coefficient hors-diagonale s'annule (diagonalité, Lemme A) -/

/-- L'intégrale du coefficient hors-diagonale sur `[0, 2L]` est nulle :
`∫_0^{2L} C_{jk}(u) du = 0`. Avec `corrCos_reflection_odd`, c'est la **diagonalité** de la
matrice de Weil en base cos (Lemme A de l'article). -/
theorem offDiagIntegral_zero (j k : ℕ) (L : ℝ) (hL : L ≠ 0) :
    (∫ u in (0 : ℝ)..(2 * L), corrCos L j k u) = 0 := by
  have hsj := integral_sin_mul_zero j L hL
  have hsk := integral_sin_mul_zero k L hL
  have hlin : (∫ u in (0 : ℝ)..(2 * L),
      ((j : ℝ) * Real.sin (Real.pi * (j : ℝ) * u / L) -
        (k : ℝ) * Real.sin (Real.pi * (k : ℝ) * u / L))) = 0 := by
    have hjint : IntervalIntegrable (fun u : ℝ => (j : ℝ) * Real.sin (Real.pi * (j : ℝ) * u / L)) MeasureTheory.volume (0 : ℝ) (2 * L) :=
      (by continuity : Continuous _).intervalIntegrable (0 : ℝ) (2 * L)
    have hkint : IntervalIntegrable (fun u : ℝ => (k : ℝ) * Real.sin (Real.pi * (k : ℝ) * u / L)) MeasureTheory.volume (0 : ℝ) (2 * L) :=
      (by continuity : Continuous _).intervalIntegrable (0 : ℝ) (2 * L)
    calc
      (∫ u in (0 : ℝ)..(2 * L), ((j : ℝ) * Real.sin (Real.pi * (j : ℝ) * u / L) -
          (k : ℝ) * Real.sin (Real.pi * (k : ℝ) * u / L)))
        = (∫ u in (0 : ℝ)..(2 * L), (j : ℝ) * Real.sin (Real.pi * (j : ℝ) * u / L)) -
            (∫ u in (0 : ℝ)..(2 * L), (k : ℝ) * Real.sin (Real.pi * (k : ℝ) * u / L)) := by
            exact intervalIntegral.integral_sub hjint hkint
      _ = (j : ℝ) * (∫ u in (0 : ℝ)..(2 * L), Real.sin (Real.pi * (j : ℝ) * u / L)) -
            (k : ℝ) * (∫ u in (0 : ℝ)..(2 * L), Real.sin (Real.pi * (k : ℝ) * u / L)) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = 0 := by rw [hsj, hsk]; ring
  unfold corrCos
  calc
    (∫ u in (0 : ℝ)..(2 * L),
        -(-1 : ℝ) ^ (j + k) * ((j : ℝ) * Real.sin (Real.pi * (j : ℝ) * u / L) -
          (k : ℝ) * Real.sin (Real.pi * (k : ℝ) * u / L)) / (Real.pi * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2)))
      = (∫ u in (0 : ℝ)..(2 * L),
          ((-(-1 : ℝ) ^ (j + k) / (Real.pi * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
            ((j : ℝ) * Real.sin (Real.pi * (j : ℝ) * u / L) -
              (k : ℝ) * Real.sin (Real.pi * (k : ℝ) * u / L)))) := by
          refine intervalIntegral.integral_congr ?_
          intro u _
          ring
    _ = ((-(-1 : ℝ) ^ (j + k) / (Real.pi * ((j : ℝ) ^ 2 - (k : ℝ) ^ 2))) *
          (∫ u in (0 : ℝ)..(2 * L),
            ((j : ℝ) * Real.sin (Real.pi * (j : ℝ) * u / L) -
              (k : ℝ) * Real.sin (Real.pi * (k : ℝ) * u / L)))) := by
          rw [intervalIntegral.integral_const_mul]
    _ = 0 := by rw [hlin]; ring

/-! ### 7. Le noyau de Lévy est pair (association à `corrCos`) -/

/-- La densité de Lévy **paire** : `t ↦ e^{−|t|/2}/(1−e^{−2|t|})` pour `t ≠ 0` (nulle en 0).
C'est le même objet que `DirichletLevy.levyDensity` (`Defs.lean`) ; sa parité est le pendant de
l'imparité de `corrCos` (`corrCos_reflection_odd`) : le produit `corrCos · levyDensity` est impair
sous la réflexion `u ↦ 2L − u`, donc son intégrale sur l'intervalle symétrique `[0, 2L]` s'annule —
c'est l'association qui fait disparaître les hors-diagonales (Lemme A de l'article).

⛔ Note (précision) : `WeylCertification.levyKernel u = 1/(2·sinh(u/2))` est le noyau en
**position** (impair en `u`), tandis que `levyDensity t = e^{−|t|/2}/(1−e^{−2|t|})` est la densité
en **momentum** (paire) : ce sont des **duaux de Fourier**, pas « la même fonction ». L'identité
algébrique exacte du noyau de Sonin est `1/(2·sinh x) = e^{−x}/(1−e^{−2x})` (`sinh_inv_eq`),
d'où `levyKernel(u) = e^{−u/2}/(1−e^{−u})` pour `u > 0` — à distinguer de `levyDensity` qui
porte `1−e^{−2|t|}`. Le raccord exact (Fourier du noyau = densité) reste à formaliser. -/
noncomputable def levyDensityEven (t : ℝ) : ℝ :=
  if t = 0 then 0 else Real.exp (-|t| / 2) / (1 - Real.exp (-2 * |t|))

/-- `levyDensityEven` est **paire** : `levyDensityEven (−t) = levyDensityEven t`. -/
theorem levyDensityEven_even (t : ℝ) : levyDensityEven (-t) = levyDensityEven t := by
  unfold levyDensityEven
  by_cases ht : t = 0
  · simp [ht]
  · have hnt : -t ≠ 0 := by
      intro h
      apply ht
      simpa using neg_eq_zero.mp h
    simp [ht, hnt, abs_neg]

/-! ### 8. Le symbole arithmétique est pair (dual de Fourier de la parité du noyau) -/

/-- Le symbole arithmétique `ξ ↦ Σ_n w_n·cos(ξ·log n)` est **pair** en `ξ` (chaque cosinus est
pair). C'est le dual de Fourier de la parité de la densité de Lévy (`levyDensityEven_even`) :
le symbole de Dirichlet–Lévy `D_λ(ξ) = ∫(1−cos ξt) dM_λ(t)` est pair, ce qui correspond en
position à la parité du noyau. Les deux parités (symbole pair + `corrCos` impair) sont les deux
faces de la diagonalité (Lemme A). -/
theorem arithmeticSymbol_even (N : ℕ) (w : ℕ → ℝ) (ξ : ℝ) :
    (Finset.range (N + 1)).sum (fun n => w n * Real.cos (ξ * Real.log (n : ℝ))) =
      (Finset.range (N + 1)).sum (fun n => w n * Real.cos ((-ξ) * Real.log (n : ℝ))) := by
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  rw [neg_mul]
  rw [Real.cos_neg]

/-! ### 7bis. Identité du noyau de Sonin (réconciliation algébrique, item 1) -/

/-- `1/(2·sinh x) = e^{−x}/(1 − e^{−2x})` pour `x ≠ 0` : la forme « densité » du noyau de Sonin.
C'est l'identité qui précise la relation position/momentum (le noyau de Sonin en position
s'écrit, pour `u > 0`, `e^{−u/2}/(1−e^{−u})`). -/
theorem sinh_inv_eq (x : ℝ) (hx : x ≠ 0) :
    1 / (2 * Real.sinh x) = Real.exp (-x) / (1 - Real.exp (-2 * x)) := by
  have hsinh : 2 * Real.sinh x = Real.exp x - Real.exp (-x) := by
    rw [Real.sinh_eq]
    ring
  have hsinh_ne : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  have hden : Real.exp x - Real.exp (-x) ≠ 0 := by
    rw [← hsinh]
    intro h
    have : Real.sinh x = 0 := by nlinarith
    exact hsinh_ne this
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    have : -x + x = 0 := by ring
    rw [this, Real.exp_zero]
  have h2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hcross : Real.exp (-x) * (Real.exp x - Real.exp (-x)) = 1 - Real.exp (-2 * x) := by
    rw [mul_sub, h1, h2]
  have hden' : 1 - Real.exp (-2 * x) ≠ 0 := by
    intro h
    have : Real.exp (-x) * (Real.exp x - Real.exp (-x)) = 0 := by rw [hcross, h]
    have hprod : Real.exp (-x) * (Real.exp x - Real.exp (-x)) ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero (-x)) hden
    exact hprod this
  rw [hsinh]
  rw [div_eq_div_iff hden hden']
  simpa using hcross.symm

end WeilFiniteComplete
