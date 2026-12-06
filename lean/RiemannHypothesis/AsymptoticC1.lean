/-
# AsymptoticC1.lean — ansatz `φ₁ ≈ cos(πt/ℓ)` et ordre de `c₁` (démarrage É1'a)

Le calcul formel de la limite semi-classique (§8.1.1, É1'a) : si le premier état excité pair
de `A_λ^geo` est approximativement le mode de Fourier `cos(πt/ℓ)` (normalisé `φ₁ ≈ cos(πt/ℓ)/√ℓ`),
alors le coefficient de rang un `c₁(λ) = ⟨cosh(t/2), φ₁⟩` a la **forme close EXACTE**

    c₁(λ) = − 2 λ^{1/2} (1 − λ⁻¹) / ( √(log λ) · (1 + 4π²/(log λ)²) ).

Elle vient de l'antiderivative standard `∫ cosh(t/2) cos(πt/ℓ) dt = −sinh(ℓ/2)/(1/4 + π²/ℓ²)`
(vérifiée numériquement : `I_num ≡ I_closed` à 1e-8 pour ℓ ∈ {1,2,4,8}). On en déduit
`|c₁(λ)| → ∞`, d'ordre `2 λ^{1/2}/√(log λ)` — exactement l'estimation de Laplace du §8.1.1.
-/

import Mathlib

open Real
open Filter
open scoped RealInnerProductSpace Topology

namespace AsymptoticC1

/-- Le coefficient d'ansatz `c₁(λ)` sous sa forme close exacte (voir l'en-tête). -/
noncomputable def c1Ansatz (lam : ℝ) : ℝ :=
  -2 * Real.sqrt lam * (1 - 1 / lam) / (Real.sqrt (Real.log lam) * (1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2))

/-- **Forme positive du coefficient d'ansatz.** Pour `λ > 1`,
`|c₁(λ)| = 2·(√λ/√(log λ))·((1−1/λ)/(1+4π²/(log λ)²))` — le numérateur et le dénominateur sont
positifs, le signe `−` est absorbé par la valeur absolue. -/
lemma c1Ansatz_abs_eq (lam : ℝ) (hlam : 1 < lam) :
    |c1Ansatz lam| = 2 * (Real.sqrt lam / Real.sqrt (Real.log lam)) *
      ((1 - 1 / lam) / (1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2)) := by
  have hlog_pos : 0 < Real.log lam := Real.log_pos hlam
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr (lt_trans zero_lt_one hlam)
  have hsqrtlog_pos : 0 < Real.sqrt (Real.log lam) := Real.sqrt_pos.mpr hlog_pos
  have hnum_pos : 0 < 2 * Real.sqrt lam * (1 - 1 / lam) := by
    have h1 : 0 < 1 - 1 / lam := by
      have hle : 1 / lam < 1 := (div_lt_one (lt_trans zero_lt_one hlam)).2 hlam
      linarith
    positivity
  have hden_pos : 0 < Real.sqrt (Real.log lam) * (1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2) := by
    have h1 : 0 < 4 * Real.pi ^ 2 / (Real.log lam) ^ 2 := by positivity
    have h2 : 0 < 1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2 := by linarith
    exact mul_pos hsqrtlog_pos h2
  dsimp [c1Ansatz]
  rw [abs_of_neg (div_neg_of_neg_of_pos (by nlinarith [hnum_pos]) hden_pos)]
  field_simp

/-- **Signe de l'ansatz.** Pour `λ > 1`, `c1Ansatz λ < 0` (numérateur positif, dénominateur
positif, facteur `−`). Sert au minorant relatif `e2_spectral_convergence_eventually` (le vrai
coefficient `c₁` est comparé à `|c1Ansatz|`, qui ne s'annule pas pour `λ > 1`). -/
lemma c1Ansatz_neg (lam : ℝ) (hlam : 1 < lam) : c1Ansatz lam < 0 := by
  have hnum_pos : 0 < 2 * Real.sqrt lam * (1 - 1 / lam) := by
    have h1 : 0 < 1 - 1 / lam := by
      have hle : 1 / lam < 1 := (div_lt_one (lt_trans zero_lt_one hlam)).2 hlam
      linarith
    positivity
  have hnum_neg : (-2 : ℝ) * Real.sqrt lam * (1 - 1 / lam) < 0 := by
    rw [show (-2 : ℝ) * Real.sqrt lam * (1 - 1 / lam) = -(2 * Real.sqrt lam * (1 - 1 / lam)) by ring]
    exact neg_lt_zero.mpr hnum_pos
  have hden_pos : 0 < Real.sqrt (Real.log lam) * (1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2) := by
    have h1 : 0 < 4 * Real.pi ^ 2 / (Real.log lam) ^ 2 :=
      div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos Real.pi_pos))
        (pow_pos (Real.log_pos hlam) 2)
    have h2 : 0 < 1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2 := by linarith
    exact mul_pos (Real.sqrt_pos.mpr (Real.log_pos hlam)) h2
  dsimp [c1Ansatz]
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- **Ordre du coefficient d'ansatz.** `|c₁(λ)| → +∞` quand `λ → +∞` (croissance
`2 λ^{1/2}/√(log λ)`). C'est le contenu quantitatif de É4' : l'ansatz `φ₁ ≈ cos(πt/ℓ)` donne un
coefficient qui ne s'annule pas et croît sans borne. -/
theorem c1Ansatz_tendsto_atTop :
    Tendsto (fun lam : ℝ => |c1Ansatz lam|) atTop atTop := by
  -- (log λ)/λ → 0⁺, donc λ/log λ → +∞
  have hlog_div : Tendsto (fun lam : ℝ => Real.log lam / lam) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := 1) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have hlog_div_gt : Tendsto (fun lam : ℝ => Real.log lam / lam) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlog_div, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with lam hlam
    exact div_pos (Real.log_pos hlam) (lt_trans zero_lt_one hlam)
  have hquot : Tendsto (fun lam : ℝ => lam / Real.log lam) atTop atTop := by
    have h := hlog_div_gt.inv_tendsto_nhdsGT_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with lam hlam
    simpa using (inv_div (Real.log lam) lam)
  have hsqrtquot : Tendsto (fun lam : ℝ => Real.sqrt (lam / Real.log lam)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hquot
  have h3 : Tendsto (fun lam : ℝ => 1 - 1 / lam) atTop (𝓝 1) := by
    have hrec : Tendsto (fun lam : ℝ => 1 / lam) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrec
  have h4 : Tendsto (fun lam : ℝ => 1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2) atTop (𝓝 1) := by
    have hlog2 : Tendsto (fun lam : ℝ => (Real.log lam) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_log_atTop
    have hq : Tendsto (fun lam : ℝ => 4 * Real.pi ^ 2 / (Real.log lam) ^ 2) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (4 * Real.pi ^ 2 : ℝ))).div_atTop hlog2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hq
  have hfac : Tendsto (fun lam : ℝ => (1 - 1 / lam) / (1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2))
      atTop (𝓝 1) := by
    change Tendsto (((fun lam : ℝ => 1 - 1 / lam) /
      (fun lam : ℝ => 1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2))) atTop (𝓝 (1 : ℝ))
    simpa using h3.div h4 (by norm_num : (1 : ℝ) ≠ 0)
  have hprod : Tendsto (fun lam : ℝ =>
      ((1 - 1 / lam) / (1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2)) * Real.sqrt (lam / Real.log lam))
      atTop atTop :=
    hfac.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hsqrtquot
  have hmain : Tendsto (fun lam : ℝ =>
      2 * (Real.sqrt lam / Real.sqrt (Real.log lam)) * ((1 - 1 / lam) / (1 + 4 * Real.pi ^ 2 / (Real.log lam) ^ 2)))
      atTop atTop := by
    refine (hprod.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with lam hlam
    rw [← Real.sqrt_div (le_of_lt (lt_trans zero_lt_one hlam)) (Real.log lam)]
    ring
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with lam hlam
  rw [c1Ansatz_abs_eq lam hlam]

end AsymptoticC1

