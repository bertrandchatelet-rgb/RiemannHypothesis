/-
# AppendixG_Fourier.lean — annexe G : Proposition E.3.7 (noyau analytique)

Formalisation du **noyau analytique** de la formule d'échantillonnage de
`proof_en_article.md` §E.3.7 :

  A. Connes, W. van Suijlekom,
  *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*,
  Commun. Math. Phys. 406:312 (2025)

## Contenu

Les deux identités intégrales sur lesquelles reposent (E.5) et (E.6) :

| Énoncé | Nom Lean |
|---|---|
| `∫₀¹ e^{w·x} dx = (e^w − 1)/w` pour `w ≠ 0` (théorème fondamental du calcul) | `integral_exp_mul` |
| orthonormalité des exponentielles : `∫₀¹ e^{2πi k x} dx = 1_{k=0}` pour `k : ℤ` | `integral_exp_int` |

La première est l'identité « terme à terme » de (E.5) pour `w = 2πi(j+z)` ; la
seconde est (E.6) pour un seul mode (`∫₀¹ e^{2πi(j+m)x} dx = 1_{j=−m}`).

## Ce qui n'est PAS dans ce fichier

L'assemblage en `ξ̂(z) = e^{iπz}(sin πz)/π · R(z)` et `ξ̂(m) = ξ_{−m}` demande,
en plus, (i) le passage de la somme finie à travers l'intégrale
(`intervalIntegral.integral_finset_sum`), (ii) l'algèbre du facteur `sinc`
(`e^{2πi(j+z)}−1 = e^{iπz}·2i·sin(π(j+z))`, `sin(π(j+z)) = (−1)^j sin(πz)`).
Le facteur `sinc` lui-même est déjà dans Mathlib
(`integral_exp_mul_I_eq_sinc`), mais les identités trigonométriques entières ne
sont pas formalisées ici. Ce fichier fournit les deux intégrales — la partie
**analytique** de E.3.7 — dont l'assemblage algébrique se fait comme en
`AppendixG_Sampling.lean`.
-/

import Mathlib

open scoped Interval

noncomputable section

namespace AppendixG

/-- **Intégrale d'une exponentielle complexe** (théorème fondamental du calcul).

```
∫₀¹ e^{w·x} dx = (e^w − 1)/w,      w ≠ 0.
```

C'est l'identité « terme à terme » de (E.5) : avec `w = 2πi(j+z)`,
`∫₀¹ e^{2πi(j+z)x} dx = (e^{2πi(j+z)} − 1)/(2πi(j+z))`. -/
theorem integral_exp_mul (w : ℂ) (hw : w ≠ 0) :
    ∫ x in (0:ℝ)..1, Complex.exp (w * (x : ℂ)) = (Complex.exp w - 1) / w := by
  have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := (1 : ℝ)) (c := w) hw
  simpa [mul_one, mul_zero, Complex.exp_zero] using h

/-- **Périodicité entière de l'exponentielle.** `e^{2πi·j} = 1` pour `j : ℤ`. -/
lemma exp_two_pi_mul_I_mul_int (j : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ)) = 1 := by
  rw [show 2 * Real.pi * Complex.I * (j : ℂ) = (j : ℂ) * (2 * Real.pi * Complex.I) by ring]
  rw [Complex.exp_int_mul (2 * Real.pi * Complex.I) j]
  have h2pi : Complex.exp (2 * Real.pi * Complex.I) = 1 := by
    rw [Complex.exp_mul_I]
    simp
  rw [h2pi, one_zpow]

/-- **Orthonormalité des exponentielles** (un mode).

```
∫₀¹ e^{2πi k x} dx = 1 si k = 0, 0 sinon,     pour k : ℤ.
```

C'est (E.6) pour un seul mode : à `x ↦ e^{2πimx}` près, `∫₀¹ e^{2πi(j+m)x}dx`
vaut `1` si `j = −m` et `0` sinon. Preuve : pour `k = 0` l'intégrande est `1` ;
pour `k ≠ 0`, `c = 2πik ≠ 0`, `integral_exp_mul` donne `(e^{2πik} − 1)/c = 0`
car `e^{2πik} = 1`. -/
theorem integral_exp_int (k : ℤ) :
    ∫ x in (0:ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (x : ℂ))
      = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [Complex.exp_zero, intervalIntegral.integral_const]
  · have hc : 2 * Real.pi * Complex.I * (k : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · norm_num
      · exact_mod_cast Real.pi_ne_zero
      · exact Complex.I_ne_zero
      · exact_mod_cast hk
    rw [integral_exp_mul (2 * Real.pi * Complex.I * (k : ℂ)) hc, exp_two_pi_mul_I_mul_int k]
    simp [hk]

/-- **Algèbre du facteur `sinc` (forme universelle).** Pour tout `w : ℂ`,

```
e^{iπw} · sin(πw) = (e^{2πiw} − 1)/(2i).
```

C'est l'identité `e^{2πi(j+z)} − 1 = e^{iπ(j+z)}·2i·sin(π(j+z))` de l'article,
écrite sans signe entier : elle découle directement de la définition
`sin z = (e^{−z·i} − e^{z·i})·i/2` et de `e^{a+b} = e^a e^b`. -/
theorem exp_mul_I_mul_sin (w : ℂ) :
    Complex.exp (Real.pi * Complex.I * w) * Complex.sin (Real.pi * w)
      = (Complex.exp (2 * Real.pi * Complex.I * w) - 1) / (2 * Complex.I) := by
  rw [Complex.sin]
  have h1 : -(Real.pi * w) * Complex.I = -(Real.pi * Complex.I * w) := by ring
  have h2 : 2 * Real.pi * Complex.I * w = (Real.pi * Complex.I * w) + (Real.pi * Complex.I * w) := by ring
  have h3 : (Real.pi * w) * Complex.I = Real.pi * Complex.I * w := by ring
  rw [h1, h3, h2]
  rw [Complex.exp_neg, Complex.exp_add]
  field_simp [Complex.I_ne_zero, Complex.exp_ne_zero]
  rw [Complex.I_sq]
  ring

/-- **Terme par terme de (E.5).** Pour `w ≠ 0`,

```
∫₀¹ e^{2πiw·x} dx = e^{iπw} · sin(πw) / (πw).
```

Assemble `integral_exp_mul` et `exp_mul_I_mul_sin`. -/
theorem integral_exp_sinc (w : ℂ) (hw : w ≠ 0) :
    ∫ x in (0:ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I * w) * (x : ℂ))
      = Complex.exp (Real.pi * Complex.I * w) * Complex.sin (Real.pi * w) / (Real.pi * w) := by
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := by norm_num [Complex.I_ne_zero]
  have hπw : Real.pi * w ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠ 0) hw
  have hc : 2 * Real.pi * Complex.I * w ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · norm_num
    · exact_mod_cast Real.pi_ne_zero
    · exact Complex.I_ne_zero
    · exact hw
  rw [integral_exp_mul (2 * Real.pi * Complex.I * w) hc]
  rw [exp_mul_I_mul_sin w]
  field_simp [hc, h2I, hπw]

/-- **Annulation du signe entier dans (E.5).** Pour `j : ℤ`, `z : ℂ`,

```
e^{iπ(j+z)} · sin(π(j+z)) = e^{iπz} · sin(πz).
```

C'est la « les deux signes se compensent » de l'article : l'identité
`exp_mul_I_mul_sin` donne, pour `w = j+z` et pour `w = z`, le même
`(e^{2πiw} − 1)/(2i)`, car `e^{2πij} = 1`. -/
theorem exp_mul_I_mul_sin_cancel (j : ℤ) (z : ℂ) :
    Complex.exp (Real.pi * Complex.I * ((j : ℂ) + z)) * Complex.sin (Real.pi * ((j : ℂ) + z))
      = Complex.exp (Real.pi * Complex.I * z) * Complex.sin (Real.pi * z) := by
  rw [exp_mul_I_mul_sin ((j : ℂ) + z), exp_mul_I_mul_sin z]
  congr 1
  have h : 2 * Real.pi * Complex.I * ((j : ℂ) + z)
      = (2 * Real.pi * Complex.I * (j : ℂ)) + (2 * Real.pi * Complex.I * z) := by ring
  rw [h, Complex.exp_add, exp_two_pi_mul_I_mul_int j, one_mul]

/-- **E.6 (forme complète, Fubini sur la somme finie).** Soit `ξ : ℤ → ℂ` et une
partie finie `s` des modes. Alors, pour tout `m : ℤ`,

```
∫₀¹ (Σ_{j∈s} ξ_j e^{2πijx}) · e^{2πimx} dx  =  ξ_{−m}  (avec ξ_k = 0 hors de s),
```

c'est-à-dire, explicitement, `= ξ (−m)` si `−m ∈ s` et `0` sinon. C'est (E.6)
assemblé : Fubini sur la somme finie (`integral_finset_sum`), la linéarité de
l'intégrale (`integral_const_mul`), `e^{a+b} = e^a e^b`, et l'orthonormalité
`integral_exp_int`. -/
theorem fourier_sum_int (ξ : ℤ → ℂ) (s : Finset ℤ) (m : ℤ) :
    (∫ x in (0:ℝ)..1,
        (∑ j ∈ s, ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
          * Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)))
      = if (-m) ∈ s then ξ (-m) else 0 := by
  calc ∫ x in (0:ℝ)..1,
          (∑ j ∈ s, ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
            * Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ))
      = ∫ x in (0:ℝ)..1,
          (∑ j ∈ s, (ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
            * Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ))) := by
            apply intervalIntegral.integral_congr
            intro x hx
            dsimp
            rw [Finset.sum_mul]
    _ = ∑ j ∈ s, ∫ x in (0:ℝ)..1,
          (ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
            * Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)) := by
            exact intervalIntegral.integral_finsetSum (fun j hj => by
              apply Continuous.intervalIntegrable
              continuity)
    _ = if (-m) ∈ s then ξ (-m) else 0 := by
            have hsum : (∑ j ∈ s, ∫ x in (0:ℝ)..1,
                  (ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
                    * Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ)))
                = ∑ j ∈ s, ξ j * (if j + m = 0 then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro j hj
              calc ∫ x in (0:ℝ)..1,
                    (ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
                      * Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ))
                  = ∫ x in (0:ℝ)..1, ξ j * (Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ))
                      * Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ))) := by
                        apply intervalIntegral.integral_congr
                        intro x hx
                        dsimp
                        ring
                _ = ξ j * ∫ x in (0:ℝ)..1, (Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ))
                      * Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ)) * (x : ℂ))) := by
                        rw [intervalIntegral.integral_const_mul]
                _ = ξ j * ∫ x in (0:ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I * ((j + m : ℤ) : ℂ)) * (x : ℂ)) := by
                        congr 1
                        apply intervalIntegral.integral_congr
                        intro x hx
                        dsimp
                        rw [← Complex.exp_add]
                        congr 1
                        norm_num [Int.cast_add]
                        ring
                _ = ξ j * (if j + m = 0 then 1 else 0) := by
                        rw [integral_exp_int (j + m)]
            rw [hsum]
            calc (∑ j ∈ s, ξ j * (if j + m = 0 then 1 else 0))
                = ∑ j ∈ s, if j = -m then ξ j else 0 := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      by_cases h : j = -m
                      · subst h
                        simp
                      · have h' : j + m ≠ 0 := fun h0 => h (eq_neg_of_add_eq_zero_left h0)
                        simp [h', h]
              _ = if (-m) ∈ s then ξ (-m) else 0 := by
                      simp

/-- **E.5 (forme complète).** Soit `ξ : ℤ → ℂ` et une partie finie `s` des modes.
Pour `z` hors des pôles `z = −j` (`j ∈ s`),

```
∫₀¹ (Σ_{j∈s} ξ_j e^{2πijx}) · e^{2πizx} dx  =  e^{iπz} · (sin πz)/π · Σ_{j∈s} ξ_j/(z+j).
```

Assemble Fubini (`integral_finsetSum`), `integral_exp_sinc` (terme à terme),
`exp_mul_I_mul_sin_cancel` (les signes `(−1)^j` se compensent) et la factorisation
de la somme. -/
theorem fourier_sum_sinc (ξ : ℤ → ℂ) (s : Finset ℤ) (z : ℂ) (hz : ∀ j ∈ s, (j : ℂ) + z ≠ 0) :
    (∫ x in (0:ℝ)..1,
        (∑ j ∈ s, ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
          * Complex.exp ((2 * Real.pi * Complex.I * z) * (x : ℂ)))
      = Complex.exp (Real.pi * Complex.I * z) * Complex.sin (Real.pi * z) / Real.pi
          * (∑ j ∈ s, ξ j / ((j : ℂ) + z)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc ∫ x in (0:ℝ)..1,
          (∑ j ∈ s, ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
            * Complex.exp ((2 * Real.pi * Complex.I * z) * (x : ℂ))
      = ∫ x in (0:ℝ)..1,
          (∑ j ∈ s, (ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
            * Complex.exp ((2 * Real.pi * Complex.I * z) * (x : ℂ))) := by
            apply intervalIntegral.integral_congr
            intro x hx
            dsimp
            rw [Finset.sum_mul]
    _ = ∑ j ∈ s, ∫ x in (0:ℝ)..1,
          (ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
            * Complex.exp ((2 * Real.pi * Complex.I * z) * (x : ℂ)) := by
            exact intervalIntegral.integral_finsetSum (fun j hj => by
              apply Continuous.intervalIntegrable
              continuity)
    _ = Complex.exp (Real.pi * Complex.I * z) * Complex.sin (Real.pi * z) / Real.pi
          * (∑ j ∈ s, ξ j / ((j : ℂ) + z)) := by
            have hterm : ∀ j ∈ s, ∫ x in (0:ℝ)..1,
                (ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
                  * Complex.exp ((2 * Real.pi * Complex.I * z) * (x : ℂ))
                = Complex.exp (Real.pi * Complex.I * z) * Complex.sin (Real.pi * z) / Real.pi
                    * (ξ j / ((j : ℂ) + z)) := by
              intro j hj
              have hπw : Real.pi * ((j : ℂ) + z) ≠ 0 := mul_ne_zero hπ (hz j hj)
              calc ∫ x in (0:ℝ)..1,
                    (ξ j * Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ)))
                      * Complex.exp ((2 * Real.pi * Complex.I * z) * (x : ℂ))
                  = ∫ x in (0:ℝ)..1, ξ j * (Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ))
                      * Complex.exp ((2 * Real.pi * Complex.I * z) * (x : ℂ))) := by
                        apply intervalIntegral.integral_congr
                        intro x hx
                        dsimp
                        ring
                _ = ξ j * ∫ x in (0:ℝ)..1, (Complex.exp ((2 * Real.pi * Complex.I * (j : ℂ)) * (x : ℂ))
                      * Complex.exp ((2 * Real.pi * Complex.I * z) * (x : ℂ))) := by
                        rw [intervalIntegral.integral_const_mul]
                _ = ξ j * ∫ x in (0:ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I * ((j : ℂ) + z)) * (x : ℂ)) := by
                        congr 1
                        apply intervalIntegral.integral_congr
                        intro x hx
                        dsimp
                        rw [← Complex.exp_add]
                        congr 1
                        ring
                _ = ξ j * (Complex.exp (Real.pi * Complex.I * ((j : ℂ) + z))
                    * Complex.sin (Real.pi * ((j : ℂ) + z)) / (Real.pi * ((j : ℂ) + z))) := by
                        rw [integral_exp_sinc ((j : ℂ) + z) (hz j hj)]
                _ = Complex.exp (Real.pi * Complex.I * z) * Complex.sin (Real.pi * z) / Real.pi
                    * (ξ j / ((j : ℂ) + z)) := by
                        rw [exp_mul_I_mul_sin_cancel j z]
                        field_simp [hπw]
            rw [Finset.sum_congr rfl hterm]
            rw [Finset.mul_sum]

end AppendixG
