/-
# AppendixG_Sampling.lean — annexe G : Proposition E.3.7 (noyau algébrique) et Corollaire E.3.8

Formalisation du **noyau algébrique** de la formule d'échantillonnage de
`proof_en_article.md` §E.3.7–E.3.8 :

  A. Connes, W. van Suijlekom,
  *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*,
  Commun. Math. Phys. 406:312 (2025)

## Contenu

`R(z) = Σ_{j} ξ_j / (z + x_j)` est la partie « résidu » de la formule (E.5).
On prouve (sur un corps commutatif `𝕜` quelconque, en pratique `𝕜 = ℂ`) :

| Énoncé | Nom Lean |
|---|---|
| décomposition en éléments simples : `R(z)·∏(z+x_l) = Σ_j ξ_j ∏_{l≠j}(z+x_l)` | `partialFractions` |
| identité d'échantillonnage : `Σ_j ξ_j ∏_{l≠j}(z+x_l) = P(−z)` | `sampling_eq_P` |
| **Corollaire E.3.8 (noyau)** : hors des pôles `z = −x_j`, `R(z) = 0 ⟺ P(−z) = 0` | `sampling_zeros_iff` |

Ici `P` est le polynôme de `AppendixG_Det.lean` (`P(s) = Σ_k ξ_k ∏_{j≠k}(x_j − s)`),
dont les racines réelles sont l'objet de E.3.5 ; `sampling_zeros_iff` est
exactement l'argument de E.3.8 qui identifie `{−s : s ∉ I_N, P(s) = 0}` comme
l'ensemble des zéros de `ξ̂` hors des entiers.

## Ce qui n'est PAS dans ce fichier (partie analytique de E.3.7)

Les égalités (E.5) et (E.6) elles-mêmes — `ξ̂(z) = e^{iπz}(sin πz)/π · R(z)` et
`ξ̂(m) = ξ_{−m}` — reposent sur l'intégration terme à terme de la transformée de
Fourier d'un polynôme trigonométrique (`∫₀¹ e^{2πi(j+z)x} dx`), donc sur le
théorème fondamental du calcul intégral complexe et l'orthogonalité des
exponentielles ; ce n'est pas formalisé ici. Ce fichier fournit la partie
**algébrique** qui, une fois (E.5) admise, donne la localisation des zéros
(E.3.8).
-/

import Mathlib
import RiemannHypothesis.AppendixG_Det

open scoped BigOperators

noncomputable section

namespace AppendixG

variable {n : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- `R(z) = Σ_j ξ_j / (z + x_j)` — la somme de la formule d'échantillonnage (E.5),
hors du facteur `e^{iπz}(sin πz)/π`. -/
def R (x ξ : Fin n → 𝕜) (z : 𝕜) : 𝕜 :=
  ∑ j : Fin n, ξ j / (z + x j)

/-- **Décomposition en éléments simples.** Pour `z` hors des pôles `−x_j`,

```
R(z) · ∏_l (z + x_l) = Σ_j ξ_j · ∏_{l ≠ j} (z + x_l).
```

C'est l'étape « multiplier par `∏(z+j) ≠ 0` » de la preuve de E.3.8. -/
theorem partialFractions (x ξ : Fin n → 𝕜) (z : 𝕜) (hz : ∀ j : Fin n, z + x j ≠ 0) :
    R x ξ z * ∏ l : Fin n, (z + x l) = ∑ j : Fin n, ξ j * ∏ l ∈ Finset.univ.erase j, (z + x l) := by
  calc R x ξ z * ∏ l : Fin n, (z + x l)
      = (∑ j : Fin n, ξ j / (z + x j)) * ∏ l : Fin n, (z + x l) := rfl
    _ = ∑ j : Fin n, (ξ j / (z + x j)) * ∏ l : Fin n, (z + x l) := by rw [Finset.sum_mul]
    _ = ∑ j : Fin n, ξ j * ∏ l ∈ Finset.univ.erase j, (z + x l) := by
          apply Finset.sum_congr rfl
          intro j _
          calc (ξ j / (z + x j)) * ∏ l : Fin n, (z + x l)
              = (ξ j / (z + x j)) * ((z + x j) * ∏ l ∈ Finset.univ.erase j, (z + x l)) := by
                    rw [Finset.mul_prod_erase (s := Finset.univ) (Finset.mem_univ j) (f := fun l => z + x l)]
              _ = ξ j * ∏ l ∈ Finset.univ.erase j, (z + x l) := by
                    field_simp [hz j]

/-- **Identité d'échantillonnage.** Le polynôme obtenu en « relevant » `R` est
précisément `P` évalué en `−z` :

```
Σ_j ξ_j ∏_{l ≠ j} (z + x_l) = P(−z).
```

C'est l'étape `∏_{l≠j}(z+l)` évalué en `z = −s` vaut `∏_{l≠j}(l−s)` de E.3.8. -/
theorem sampling_eq_P (x ξ : Fin n → 𝕜) (z : 𝕜) :
    (∑ j : Fin n, ξ j * ∏ l ∈ Finset.univ.erase j, (z + x l)) = P x ξ (-z) := by
  rw [P]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.prod_congr rfl
  intro l _
  ring

/-- **Corollaire E.3.8 (noyau algébrique).** Hors des pôles `z = −x_j`, les zéros
de `R` sont exactement les `z` tels que `P(−z) = 0` :

```
R(z) = 0  ⟺  P(−z) = 0.
```

L'ensemble des zéros de `ξ̂` (hors des entiers) est donc `{ −s : s ∉ I_N, P(s) = 0 }`,
comme annoncé en (E.7) ; leur réalité est donnée par le théorème spectral
E.3.5 (`charpoly_root_im_eq_zero`). -/
theorem sampling_zeros_iff (x ξ : Fin n → 𝕜) (z : 𝕜) (hz : ∀ j : Fin n, z + x j ≠ 0) :
    R x ξ z = 0 ↔ P x ξ (-z) = 0 := by
  have hprod_ne : (∏ l : Fin n, (z + x l)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l _
    exact hz l
  have hmain : R x ξ z * (∏ l : Fin n, (z + x l)) = P x ξ (-z) := by
    rw [partialFractions x ξ z hz, sampling_eq_P x ξ z]
  constructor
  · intro h
    have := congrArg (fun t : 𝕜 => t * ∏ l : Fin n, (z + x l)) h
    rw [zero_mul] at this
    rwa [hmain] at this
  · intro h
    have hmul : R x ξ z * (∏ l : Fin n, (z + x l)) = 0 := by
      rw [hmain, h]
    exact (mul_eq_zero.mp hmul).resolve_right hprod_ne

end AppendixG
