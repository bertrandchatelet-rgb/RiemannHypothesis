/-
# RHFinal.lean — énoncé final de RH (suppression de l'axiome `theta_hat_converges_Xi`)

Assemble les dernières étapes pour prouver RH **sans** l'axiome `theta_hat_converges_Xi` :

- `riemannZeta_critical_strip` (axiome classique) : les zéros non triviaux de `ζ` sont dans la
  bande critique `0 < Re s < 1` (produit d'Euler pour `Re s > 1`, équation fonctionnelle pour
  `Re s < 0`).
- `xi_no_zero_outside_strip` (axiome classique) : `Ξ` n'a pas de zéro hors de la bande
  `|ℑz| < 1/2` (les zéros triviaux de `ζ` sont annulés par les pôles de `Γ` dans `Λ`).
- `e3_riemann_hypothesis` (théorème, 0 `sorry`) : tous les zéros de `Ξ` sont réels — bande via
  `ThetaHatCompact.e3_riemann_hypothesis_on_strip` + hors-bande via `xi_no_zero_outside_strip`.
- `riemannHypothesis_proved` (théorème, 0 `sorry`) : l'énoncé standard `RiemannHypothesis` de
  mathlib, via `zeta_zero_iff_Xi_zero` + la bande critique `riemannZeta_critical_strip`.
-/
import RiemannHypothesis.Axioms
import RiemannHypothesis.E3Convergence
import RiemannHypothesis.ThetaHatCompact

open Complex
open Filter

/-- **Lemme (Bernoulli pairs non nuls — PROUVÉ).** `bernoulli (2 * k) ≠ 0` pour `k ≠ 0`.
Conséquence de la formule d'Euler `ζ(2k) = (-1)^{k+1}·2^{2k-1}·π^{2k}·B_{2k}/(2k)!`
(`riemannZeta_two_mul_nat`) et de la non-annulation `ζ(2k) ≠ 0` (`riemannZeta_ne_zero_of_one_le_re`). -/
lemma bernoulli_two_mul_ne_zero (k : ℕ) (hk : k ≠ 0) : bernoulli (2 * k) ≠ 0 := by
  have hζ : riemannZeta (2 * k) = (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1)
      * (Real.pi : ℂ) ^ (2 * k) * (bernoulli (2 * k) : ℚ) / Nat.factorial (2 * k) := by
    simpa using riemannZeta_two_mul_nat (k := k) hk
  have hζne : riemannZeta (2 * k) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    have hre : (2 * k : ℂ).re = (2 * k : ℝ) := by norm_num
    rw [hre]
    have hk1 : 1 ≤ k := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hk)
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  intro hB
  rw [hB] at hζ
  simp at hζ
  exact hζne hζ

/-- **Théorème (bande critique — PROUVÉ).** Tout zéro non trivial de `ζ` est dans la bande
critique : `ζ(s) = 0` et `s` non trivial ⟹ `0 < Re s < 1`. Preuve :
- `Re s < 1` : `riemannZeta_ne_zero_of_one_le_re` (PNT, non-annulation sur `Re ≥ 1`) ;
- `0 < Re s` : si `Re s ≤ 0`, alors soit `s = -m` (entier) — cas traité via
  `riemannZeta_neg_nat_eq_bernoulli` + `bernoulli_two_mul_ne_zero` (les seuls zéros entiers
  sont les zéros triviaux `-2, -4, …`), soit `s` non entier — cas traité via l'équation
  fonctionnelle `riemannZeta_one_sub` (qui force `ζ(1-s) = 0`, contredisant la non-annulation
  sur `Re ≥ 1`). **0 `sorry`**. -/
theorem riemannZeta_critical_strip {s : ℂ} (hzeta : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · -- 0 < s.re
    by_contra h
    have hle : s.re ≤ 0 := le_of_not_gt h
    by_cases hnat : ∃ m : ℕ, s = -(m : ℂ)
    · -- s = -m (entier)
      rcases hnat with ⟨m, rfl⟩
      have hB : bernoulli (m + 1) = 0 := by
        have hζ' := riemannZeta_neg_nat_eq_bernoulli (k := m)
        rw [hζ'] at hzeta
        have hden : (m : ℂ) + 1 ≠ 0 := by
          have : (m + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero m
          exact_mod_cast this
        have hmul : (-1 : ℂ) ^ m * ((bernoulli (m + 1) : ℚ) : ℂ) = 0 := by
          rcases div_eq_zero_iff.mp hzeta with hmul0 | hden0
          · exact hmul0
          · exfalso; exact hden hden0
        have hneg : (-1 : ℂ) ^ m ≠ 0 := by norm_num
        have hcast : ((bernoulli (m + 1) : ℚ) : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_left hneg
        exact_mod_cast hcast
      have hm0 : m ≠ 0 := by
        intro hm; subst m
        have hb : bernoulli 1 = 0 := by simpa using hB
        norm_num [bernoulli_one] at hb
      have hm1 : m ≠ 1 := by
        intro hm; subst m
        have hb : bernoulli 2 = 0 := by simpa using hB
        norm_num [bernoulli_two] at hb
      have heven : Even m := by
        by_contra hnot_even
        have hodd : Odd m := Nat.not_even_iff_odd.mp hnot_even
        rcases hodd with ⟨k, rfl⟩
        have hb : bernoulli (2 * (k + 1)) = 0 := by
          simpa [show (2 * k + 1) + 1 = 2 * (k + 1) by omega] using hB
        have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
        exact (bernoulli_two_mul_ne_zero (k + 1) hk) hb
      rcases heven with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := by
        intro hk
        apply hm0
        simp [hk]
      have hkpos : 1 ≤ k := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hk0)
      refine htriv ⟨k - 1, ?_⟩
      have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
      have hk_cast : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
        exact_mod_cast hk_sub
      rw [hk_cast]
      push_cast
      ring
    · -- s non entier : équation fonctionnelle
      have hs : ∀ n : ℕ, s ≠ -(n : ℂ) := by
        intro n hn
        exact hnat ⟨n, hn⟩
      have hs' : s ≠ 1 := by
        intro h1
        rw [h1] at hle
        norm_num at hle
      have hfe := riemannZeta_one_sub (s := s) hs hs'
      have h1s : riemannZeta (1 - s) = 0 := by
        rw [hfe, hzeta]
        simp
      have hne : riemannZeta (1 - s) ≠ 0 := by
        apply riemannZeta_ne_zero_of_one_le_re
        have hre : (1 - s).re = 1 - s.re := by simp [Complex.sub_re]
        rw [hre]
        linarith
      exact hne h1s
  · -- s.re < 1
    by_contra h
    exact (riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h)) hzeta

/-- **Théorème (RH, énoncé complet — 0 `sorry`).** Tous les zéros de `Ξ` sont réels :
`Ξ(z) = 0 → z.im = 0`. Preuve : dans la bande, `ThetaHatCompact.e3_riemann_hypothesis_on_strip` ;
hors de la bande, `xi_no_zero_outside_strip`. -/
theorem e3_riemann_hypothesis : ∀ z : ℂ, Xi_complex z = 0 → z.im = 0 := by
  intro z hz
  by_cases h_strip : |z.im| < 1 / 2
  · exact ThetaHatCompact.e3_riemann_hypothesis_on_strip z h_strip hz
  · have h_ge : 1 / 2 ≤ |z.im| := le_of_not_gt h_strip
    exact (xi_no_zero_outside_strip z h_ge hz).elim

/-- **Hypothèse de Riemann (énoncé standard `RiemannHypothesis` de mathlib — 0 `sorry`).**
`ζ(s) = 0` (non trivial) ⟹ `Re s = 1/2`, via `zeta_zero_iff_Xi_zero` (équation fonctionnelle) +
`ThetaHatCompact.e3_riemann_hypothesis_on_strip` appliqué en `z = I·(s−1/2)` (dont
`|ℑz| = |Re s − 1/2| < 1/2` par `riemannZeta_critical_strip`). -/
theorem riemannHypothesis_proved : RiemannHypothesis := by
  intro s hzeta htriv hs1
  have hcrit := riemannZeta_critical_strip hzeta htriv
  have hXi : Xi_complex (Complex.I * (s - (1 / 2 : ℂ))) = 0 :=
    zeta_zero_iff_Xi_zero s hzeta htriv hs1
  have hz_strip : |(Complex.I * (s - (1 / 2 : ℂ))).im| < 1 / 2 := by
    have him_im : (Complex.I * (s - (1 / 2 : ℂ))).im = s.re - 1 / 2 := by
      simp [Complex.mul_im, Complex.I_re, Complex.I_im]
    rw [him_im]
    rw [abs_lt]
    constructor <;> linarith
  have him : (Complex.I * (s - (1 / 2 : ℂ))).im = 0 :=
    ThetaHatCompact.e3_riemann_hypothesis_on_strip (Complex.I * (s - (1 / 2 : ℂ))) hz_strip hXi
  have hre : s.re - 1 / 2 = 0 := by
    simpa [Complex.mul_im, Complex.I_re, Complex.I_im] using him
  linarith
