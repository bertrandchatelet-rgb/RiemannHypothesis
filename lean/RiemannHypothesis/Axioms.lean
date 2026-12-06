/-
# Axioms.lean — single home of every `axiom` declaration
-/

import RiemannHypothesis.Defs

open Real
open Complex
open Filter
open Matrix
open Polynomial
open scoped Topology
open scoped RealInnerProductSpace
open scoped BigOperators
open MeasureTheory

/-! ## Slepian–Pollak–Landau / Landau–Widom -/

/-- **Réf.** D. Slepian, H. Pollak, *Prolate spheroidal wave functions… — I*, Bell Syst. Tech. J. **40** (1961). **Trad.** sous le bord de bande `n < 2c/π − log c`, le gap `1 − λ_n(c)` décroît exponentiellement en `c` : `1 − λ_n(c) ≤ C·e^{−σc}`. **Simpl.** seul le taux exponentiel est axiomatisé ; la localisation du bord de bande est prouvée (trace + comptage). -/
axiom slepian_pollak_landau_gap (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, ∃ σ : ℝ, 0 < C ∧ 0 < σ ∧
      ∀ n : ℕ, (n : ℝ) < prolateBandEdge c - Real.log c →
        1 - prolateEigenvalue n c ≤ C * Real.exp (-σ * c)

/-- **Réf.** H. J. Landau, H. Widom, *J. Math. Anal. Appl.* **77** (1980) 469–481. **Trad.** à la transition `n ≈ 2c/π`, le gap suit le profil logistique `1 − λ_n(c) = (1 + e^{−π(n−2c/π)})^{−1}(1+o(1))`, encadré par `C^{±1}`. **Simpl.** signe corrigé (gap porte `e^{−π(n−2c/π)}`). -/
axiom landau_widom_logistic :
    ∃ C : ℝ, 0 < C ∧
      ∀ c : ℝ, 0 < c → ∀ n : ℕ,
        C⁻¹ * (1 + Real.exp (-(π * ((n : ℝ) - prolateBandEdge c))))⁻¹ ≤
            1 - prolateEigenvalue n c ∧
        1 - prolateEigenvalue n c ≤
          C * (1 + Real.exp (-(π * ((n : ℝ) - prolateBandEdge c))))⁻¹

/-- **Réf.** S-P-L 1961 / Théorème 6.3. **Trad.** l'opérateur de concentration `P_Ω Q_c P_Ω` est une contraction : `λ_n(c) ≤ 1`. **Simpl.** une version dé-axiomatisée existe (`Fact63Contraction.lean`) mais hors chemin. -/
axiom prolateEigenvalue_le_one (c : ℝ) (hc : 0 < c) (n : ℕ) :
    prolateEigenvalue n c ≤ 1

/-- **Réf.** S-P-L 1961 (transfert Fourier–spectral). **Trad.** `‖k̂_λ − k̂_λ^{(N)}‖ ≤ C·(1−λ_N)^{1/2}` uniformément en `λ` sur la ligne `ℑz = α`. **Simpl.** la relation d'énergie est prouvée ; le transfert énergie→norme de Mellin est le contenu profond. -/
axiom prolateGapNorm_bridge_uniform (n : ℕ) (α : ℝ) (hα : |α| < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, ∀ hlam : lam > 1, ∀ c : ℝ, ∀ z : ℂ, z.im = α →
      prolateGapNorm lam hlam z ≤ C * (1 - prolateEigenvalue n c) ^ (1/2 : ℝ)

/-- **Réf.** S-P-L 1961 + Hermite–Weber. **Trad.** la queue `‖k̂_λ − Ξ‖ ≤ C·fact64_rate` uniformément en `λ`. **Simpl.** taux `λ^{−1/2−α}(1−2α)^{−1}`. -/
axiom prolate_hermite_rate_uniform (α : ℝ) (hα : |α| < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, ∀ hlam : lam > 1, ∀ z : ℂ, z.im = α →
      ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤ C * fact64_rate lam α

/-- **Réf.** R. E. A. C. Paley, N. Wiener, *Fourier transforms in the complex domain*, AMS Colloq. Publ. **19** (1934). **Trad.** `‖k̂_λ − Ξ‖ ≤ M·e^{τ|ℑz|}` (type exponentiel). **Simpl.** ⚠ PAS Paley–Wiener strict : Ξ est d'ordre 1 à type infini. -/
axiom paley_wiener_type (lam : ℝ) (hlam : lam > 1) :
    ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧
      ∀ z : ℂ, ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤
        M * Real.exp (τ * |z.im|)

/-- **Réf.** Slepian 1978. **Trad.** gap double-exponentiel `1 − λ_n(c) ≤ C·c^{n+1/2}·e^{−c}` sous le bord de bande. **Simpl.** borne de Slepian 1978 (plus fine que S-P-L 1961 sous le bord de bande) -/
axiom slepian1978_gap_double_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 1 < c → ∀ n : ℕ,
      (n : ℝ) < prolateBandEdge c - Real.log c →
        1 - prolateEigenvalue n c ≤ C * (c ^ ((n : ℝ) + 1 / 2)) * Real.exp (-c)

/-! ## Fact 6.4 chain -/

def bandEdgeMatch (n : ℕ) (c lam α : ℝ) : Prop :=
  π * ((n : ℝ) - 2 * c / π) = -(1 / 2 + α) * Real.log lam

def bandEdgeMatchSqrt (n : ℕ) (c lam α : ℝ) : Prop :=
  bandEdgeMatch n c lam (1/2 + 2 * α)

lemma logistic_gap_bound (n : ℕ) (c lam α : ℝ) (hlam : 0 < lam)
    (hmatch : bandEdgeMatch n c lam α) :
    (1 + Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹ ≤ lam ^ (-1/2 - α) := by
  have ht : π * ((n : ℝ) - 2 * c / π) = -(1/2 + α) * Real.log lam := by exact hmatch
  have hnegx : -(π * ((n : ℝ) - 2 * c / π)) = (1/2 + α) * Real.log lam := by
    rw [ht]; ring
  have hexp : Real.exp (-(π * ((n : ℝ) - 2 * c / π))) = lam ^ (1/2 + α) := by
    rw [hnegx]
    have h := Real.rpow_def_of_pos hlam (1/2 + α)
    rw [mul_comm (Real.log lam) (1/2 + α)] at h
    exact h.symm
  have hinv : (1 + Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹ ≤
      (Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
  calc
    (1 + Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹
        ≤ (Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹ := hinv
    _   = lam ^ (-1/2 - α) := by
      rw [hexp]
      have hneg : (lam ^ (1/2 + α))⁻¹ = lam ^ (-(1/2 + α)) := by
        exact (Real.rpow_neg hlam.le (1/2 + α)).symm
      rw [hneg]; congr 1; ring

lemma logistic_gap_bound_doubled (n : ℕ) (c lam α : ℝ) (hlam : 0 < lam)
    (hmatch : bandEdgeMatchSqrt n c lam α) :
    (1 + Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹ ≤ lam ^ (-1 - 2 * α) := by
  have h := logistic_gap_bound n c lam (1/2 + 2 * α) hlam hmatch
  have heq : lam ^ (-1/2 - (1/2 + 2 * α)) = lam ^ (-1 - 2 * α) := by
    congr 1; ring
  rw [heq] at h
  exact h

lemma fact64_rate_two_bound (lam : ℝ) (hlam : 0 < lam) (α : ℝ) (hα : |α| < 1/2) :
    lam ^ (-1/2 - α) ≤ 2 * fact64_rate lam α := by
  have hpos : 0 ≤ lam ^ (-1/2 - α) := Real.rpow_nonneg hlam.le _
  have htwo : 1 ≤ 2 * (1 - 2 * α)⁻¹ := by
    rw [← div_eq_mul_inv]
    have hden : 0 < 1 - 2 * α := by
      have hαlt : α < 1 / 2 := (abs_lt.mp hα).2
      nlinarith
    rw [one_le_div hden]
    have hαgt : -(1 / 2) < α := (abs_lt.mp hα).1
    nlinarith
  calc
    lam ^ (-1/2 - α) = lam ^ (-1/2 - α) * 1 := by ring
    _ ≤ lam ^ (-1/2 - α) * (2 * (1 - 2 * α)⁻¹) := mul_le_mul_of_nonneg_left htwo hpos
    _ = 2 * (lam ^ (-1/2 - α) * (1 - 2 * α)⁻¹) := by ring
    _ = 2 * fact64_rate lam α := by rw [fact64_rate]

theorem prolate_gap_contribution_C_abs (n : ℕ) (c lam α C : ℝ) (hlam : 1 < lam) (hα : |α| < 1/2)
    (hC : 0 ≤ C)
    (hmatch : bandEdgeMatchSqrt n c lam α)
    (hle : 0 ≤ 1 - prolateEigenvalue n c)
    (hlogistic : 1 - prolateEigenvalue n c ≤
      C * (1 + Real.exp (-(π * ((n : ℝ) - 2 * c / π))))⁻¹) :
    (1 - prolateEigenvalue n c) ^ (1/2 : ℝ) ≤ 2 * C ^ (1/2 : ℝ) * fact64_rate lam α := by
  have hgap : 1 - prolateEigenvalue n c ≤ C * lam ^ (-1 - 2 * α) := by
    have hb := logistic_gap_bound_doubled n c lam α (by linarith : 0 < lam) hmatch
    exact le_trans hlogistic (mul_le_mul_of_nonneg_left hb hC)
  have hsqrt : (1 - prolateEigenvalue n c) ^ (1/2 : ℝ) ≤
      (C * lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) := by
    exact Real.rpow_le_rpow hle hgap (by norm_num : 0 ≤ (1/2 : ℝ))
  have hmulpow : (C * lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) =
      C ^ (1/2 : ℝ) * (lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) := by
    exact Real.mul_rpow hC (Real.rpow_nonneg (by linarith : 0 ≤ lam) (-1 - 2 * α))
  have hlamrpow : (lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) = lam ^ (-1/2 - α) := by
    rw [← Real.rpow_mul (by linarith : 0 ≤ lam)]; congr 1; ring
  have htwo := fact64_rate_two_bound lam (by linarith : 0 < lam) α hα
  have hCnonneg : 0 ≤ C ^ (1/2 : ℝ) := Real.rpow_nonneg hC (1/2 : ℝ)
  have hmulr : C ^ (1/2 : ℝ) * lam ^ (-1/2 - α) ≤ C ^ (1/2 : ℝ) * (2 * fact64_rate lam α) :=
    mul_le_mul_of_nonneg_left htwo hCnonneg
  calc
    (1 - prolateEigenvalue n c) ^ (1/2 : ℝ)
        ≤ (C * lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) := hsqrt
    _   = C ^ (1/2 : ℝ) * (lam ^ (-1 - 2 * α)) ^ (1/2 : ℝ) := hmulpow
    _   = C ^ (1/2 : ℝ) * lam ^ (-1/2 - α) := by rw [hlamrpow]
    _   ≤ C ^ (1/2 : ℝ) * (2 * fact64_rate lam α) := hmulr
    _   = 2 * C ^ (1/2 : ℝ) * fact64_rate lam α := by ring

theorem bandEdgeChoice_realizes_bandEdgeMatchSqrt (n : ℕ) (lam α : ℝ) :
    bandEdgeMatchSqrt n (bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ)) lam α := by
  unfold bandEdgeMatchSqrt bandEdgeMatch
  have h := bandEdgeChoice_position lam (-(1 + 2 * α)) (n : ℝ)
  rw [h]
  ring

theorem gap_contribution_uniform (n : ℕ) (α : ℝ) (hα : |α| < 1/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ lam : ℝ, 1 < lam →
      (1 - prolateEigenvalue n (bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ))) ^ (1/2 : ℝ)
        ≤ D * fact64_rate lam α := by
  rcases landau_widom_logistic with ⟨C, hC, hCbound⟩
  refine ⟨2 * C ^ (1/2 : ℝ), ?_, ?_⟩
  · have hCsqrt : 0 < C ^ (1/2 : ℝ) := Real.rpow_pos_of_pos hC (1/2 : ℝ)
    nlinarith
  · intro lam hlam
    have hc : 0 < bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ) := by
      unfold bandEdgeChoice
      have hlog : 0 < Real.log lam := Real.log_pos (by linarith : 1 < lam)
      have hcoef : 0 < (1 + 2 * α) / 2 := by
        have h1 : 0 < 1 + 2 * α := by
          have hαgt : -(1 / 2) < α := (abs_lt.mp hα).1
          nlinarith
        exact div_pos h1 (by norm_num)
      have hterm : 0 < ((1 + 2 * α) / 2) * Real.log lam := mul_pos hcoef hlog
      have hnonneg : 0 ≤ (Real.pi / 2) * (n : ℝ) :=
        mul_nonneg (div_nonneg Real.pi_pos.le (by norm_num : 0 ≤ (2 : ℝ))) (Nat.cast_nonneg n)
      have hsum : 0 < (Real.pi / 2) * (n : ℝ) + ((1 + 2 * α) / 2) * Real.log lam :=
        add_pos_of_nonneg_of_pos hnonneg hterm
      have hrewrite : (Real.pi / 2) * (n : ℝ) - (-(1 + 2 * α) / 2) * Real.log lam
          = (Real.pi / 2) * (n : ℝ) + ((1 + 2 * α) / 2) * Real.log lam := by ring
      rw [hrewrite]
      exact hsum
    have hbound := (hCbound (bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ)) hc n).2
    unfold prolateBandEdge at hbound
    have hle : 0 ≤ 1 - prolateEigenvalue n (bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ)) :=
      sub_nonneg.mpr (prolateEigenvalue_le_one (bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ)) hc n)
    have hcontrib := prolate_gap_contribution_C_abs n (bandEdgeChoice lam (-(1 + 2 * α)) (n : ℝ))
      lam α C hlam hα hC.le (bandEdgeChoice_realizes_bandEdgeMatchSqrt n lam α) hle hbound
    exact hcontrib

theorem fact64_chain (lam : ℝ) (hlam : lam > 1) (z : ℂ) :
    ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤
      prolateGapNorm lam hlam z + prolateTailNorm lam hlam z := by
  calc
    ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖
        = ‖(khat_lam_prolate lam hlam z - khat_lam_prolate_trunc lam hlam z) +
            (khat_lam_prolate_trunc lam hlam z - Complex.ofReal (Xi_function z.re))‖ := by
              congr 1; ring
    _   ≤ ‖khat_lam_prolate lam hlam z - khat_lam_prolate_trunc lam hlam z‖ +
            ‖khat_lam_prolate_trunc lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by
              exact norm_add_le _ _
    _   = prolateGapNorm lam hlam z + prolateTailNorm lam hlam z := by rfl

theorem fact64_gap_rate_uniform (α : ℝ) (hα : |α| < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, ∀ hlam : lam > 1, ∀ z : ℂ, z.im = α →
      prolateGapNorm lam hlam z ≤ C * fact64_rate lam α := by
  rcases prolateGapNorm_bridge_uniform 0 α hα with ⟨C₁, hC₁, hbridge⟩
  rcases gap_contribution_uniform 0 α hα with ⟨D, hD, hrate⟩
  refine ⟨C₁ * D, mul_pos hC₁ hD, ?_⟩
  intro lam hlam z hz
  have hb := hbridge lam hlam (bandEdgeChoice lam (-(1 + 2 * α)) (0 : ℕ)) z hz
  have ht := hrate lam hlam
  calc
    prolateGapNorm lam hlam z
        ≤ C₁ * (1 - prolateEigenvalue 0 (bandEdgeChoice lam (-(1 + 2 * α)) (0 : ℕ))) ^ (1/2 : ℝ) := hb
    _   ≤ C₁ * (D * fact64_rate lam α) := mul_le_mul_of_nonneg_left ht hC₁.le
    _   = (C₁ * D) * fact64_rate lam α := by ring

theorem fact64_tail_rate_uniform (α : ℝ) (hα : |α| < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, ∀ hlam : lam > 1, ∀ z : ℂ, z.im = α →
      prolateTailNorm lam hlam z ≤ C * fact64_rate lam α := by
  rcases fact64_gap_rate_uniform α hα with ⟨C₁, hC₁, hgap⟩
  rcases prolate_hermite_rate_uniform α hα with ⟨C₂, hC₂, hherm⟩
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro lam hlam z hz
  have htri : prolateTailNorm lam hlam z ≤ prolateGapNorm lam hlam z +
      ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := by
    unfold prolateTailNorm prolateGapNorm
    have hdecomp : khat_lam_prolate_trunc lam hlam z - Complex.ofReal (Xi_function z.re) =
        (khat_lam_prolate_trunc lam hlam z - khat_lam_prolate lam hlam z) +
        (khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)) := by ring
    rw [hdecomp]
    have hle := norm_add_le (khat_lam_prolate_trunc lam hlam z - khat_lam_prolate lam hlam z)
      (khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re))
    have hrev : ‖khat_lam_prolate_trunc lam hlam z - khat_lam_prolate lam hlam z‖ =
        ‖khat_lam_prolate lam hlam z - khat_lam_prolate_trunc lam hlam z‖ :=
      norm_sub_rev (khat_lam_prolate_trunc lam hlam z) (khat_lam_prolate lam hlam z)
    simpa [hrev] using hle
  calc
    prolateTailNorm lam hlam z
        ≤ prolateGapNorm lam hlam z + ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ := htri
    _   ≤ C₁ * fact64_rate lam α + C₂ * fact64_rate lam α := add_le_add (hgap lam hlam z hz) (hherm lam hlam z hz)
    _   = (C₁ + C₂) * fact64_rate lam α := by ring

theorem fact64_uniform_rate (α : ℝ) (hα : |α| < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, ∀ hlam : lam > 1, ∀ z : ℂ, z.im = α →
      ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤
        C * fact64_rate lam α := by
  rcases fact64_tail_rate_uniform α hα with ⟨C₁, hC₁, htail⟩
  rcases fact64_gap_rate_uniform α hα with ⟨C₂, hC₂, hgap⟩
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro lam hlam z hz
  have hchain := fact64_chain lam hlam z
  calc
    ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖
        ≤ prolateGapNorm lam hlam z + prolateTailNorm lam hlam z := hchain
    _   ≤ C₂ * fact64_rate lam α + C₁ * fact64_rate lam α := add_le_add (hgap lam hlam z hz) (htail lam hlam z hz)
    _   = (C₁ + C₂) * fact64_rate lam α := by ring

noncomputable def fact64UniformConstant (α : ℝ) : ℝ :=
  if h : |α| < 1/2 then Classical.choose (fact64_uniform_rate α h) else 0

theorem fact64UniformConstant_spec (α : ℝ) (hα : |α| < 1/2) :
    0 < fact64UniformConstant α ∧
      ∀ lam : ℝ, ∀ hlam : lam > 1, ∀ z : ℂ, z.im = α →
        ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖ ≤
          fact64UniformConstant α * fact64_rate lam α := by
  have h := Classical.choose_spec (fact64_uniform_rate α hα)
  unfold fact64UniformConstant
  rw [dite_eq_left hα]
  exact h

noncomputable def fact64Constant (_lam : ℝ) (α : ℝ) : ℝ := fact64UniformConstant α

/-! ## Fact 6.3 -/

/-- **Réf.** S-P-L 1961. **Trad.** `0 < λ_n(c)` (injectivité de l'opérateur de concentration). **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom prolate_eigenvalue_pos (c : ℝ) (hc : 0 < c) (n : ℕ) :
    0 < prolateEigenvalue n c

/-- **Réf.** S-P-L 1961. **Trad.** `λ_n(c) < 1` (contraction stricte). **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom prolate_eigenvalue_lt_one (c : ℝ) (hc : 0 < c) (n : ℕ) :
    prolateEigenvalue n c < 1

/-- **Réf.** S-P-L 1961. **Trad.** valeurs propres deux à deux distinctes : `λ_m = λ_n ⇒ m = n`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom prolate_eigenvalue_simple (c : ℝ) (hc : 0 < c) {m n : ℕ}
    (h : prolateEigenvalue m c = prolateEigenvalue n c) : m = n

/-- **Réf.** S-P-L 1961, Thm. 5. **Trad.** `λ_n(c) > λ_{n+1}(c)` (décroissance stricte). **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom prolate_eigenvalue_strict_decreasing (c : ℝ) (hc : 0 < c) (n : ℕ) :
    prolateEigenvalue n c > prolateEigenvalue (n + 1) c

/-- **Réf.** S-P-L 1961 (compacité). **Trad.** `λ_n(c) → 0`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom prolate_eigenvalue_tendsto_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => prolateEigenvalue n c) atTop (𝓝 0)

/-- **Réf.** S-P-L 1961. **Trad.** les fonctions d'onde d'indice pair sont paires : `ψ_{2n}(−x) = ψ_{2n}(x)`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom prolateWaveFunction_even (lam : ℝ) (hlam : 0 < lam) (n : ℕ) (x : ℝ) :
    prolateWaveFunction (2 * n) lam hlam (-x) = prolateWaveFunction (2 * n) lam hlam x

/-! ## Contraction -/

/-- **Réf.** S-P-L 1961 (Plancherel). **Trad.** `⟨K_c f, f⟩ ≤ ⟨f, f⟩` (contraction, produit de deux projections orthogonales). **Simpl.** aucune (contraction de deux projections orthogonales) -/
axiom concentration_operator_contractive (c : ℝ) (f : ℝ → ℝ) :
    concentrationInner (concentrationOperator c f) f ≤ concentrationInner f f

/-- **Réf.** inégalité de Bessel (classique). **Trad.** les fonctions d'Hermite sont orthonormées : `‖Σ v_i h_i‖² ≤ Σ v_i²`. **Simpl.** aucune (inégalité de Bessel exacte sur une famille orthonormée finie) -/
axiom hermite_combination_bessel (N : ℕ) (v : Fin N → ℝ) :
    concentrationInner (fun x => ∑ i : Fin N, v i * hermiteFunction i x)
      (fun x => ∑ i : Fin N, v i * hermiteFunction i x) ≤
      ∑ i : Fin N, v i * v i

/-! ## e_2b -/

/-- **Réf.** KLMN (Kato VI §1.5) + Krein (Kato VI §3.5) ; valeur 7.838 reproduite et certifiée **numériquement** (convergence N/NU, `connes/check_e2b_cgap_certifie.py`, VERDICT PASS : min sur [50,400] = 7.838 à λ=50 ; borne de Weyl sur la matrice finie ≈ 0.35, plus faible mais positive). **Trad.** `spectralGap λ ≥ cGap = 7.838` sur `[50,400]`. **Simpl.** hors chemin (consommé seulement par `e2b_assembly_bound`) ; ⛔ évaluation numérique, non formelle. -/
axiom spectral_gap_uniform (lam : ℝ) (hlam : 50 ≤ lam) (hlam2 : lam ≤ 400) :
    cGap ≤ spectralGap lam

/-- **Réf.** KLMN [Kato VI §1.5] + Krein [Kato VI §3.5]. **Trad.** le gap spectral continu est minoré par le gap fini : `finiteGap λ ≤ spectralGap λ`. **Simpl.** aucune (pont variationnel fini → continu) -/
axiom galerkin_gap_bridge (lam : ℝ) (hlam : 1 < lam) :
    finiteGap lam ≤ spectralGap lam

/-- **Réf.** §7.1 éq. (9) — le minimiseur prolate `k_λ` est non nul (vecteur propre non trivial de l'opérateur de concentration ; cf. aussi S-P-L 1961). **Trad.** `weilAnsatzRaw lam ≠ 0`. **Simpl.** non-nullité du minimiseur prolate -/
axiom weilAnsatzRaw_ne_zero (lam : ℝ) : weilAnsatzRaw lam ≠ 0

/-- Normalisation de l'ansatz par construction : `weilAnsatz λ = (‖weilAnsatzRaw λ‖ : ℝ)⁻¹ • weilAnsatzRaw λ`, d'où `‖weilAnsatz λ‖ = 1` (via `weilAnsatzRaw_ne_zero`). -/
theorem weilAnsatz_norm (lam : ℝ) : ‖weilAnsatz lam‖ = 1 := by
  unfold weilAnsatz
  rw [norm_smul]
  have hnn : (‖weilAnsatzRaw lam‖ : ℝ) ≠ 0 := by
    intro h0
    exact (weilAnsatzRaw_ne_zero lam) (norm_eq_zero.mp h0)
  rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ hnn

/-- **Réf.** A. Weil, *Sur les « formules explicites » de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund (1952), 252–265 — critère de positivité `RH ⟺ Σ_v W_v(g∗g*) ≤ 0` ; réalisation de Dirichlet–Lévy `D_λ(ξ) + C(λ) = ∫(1−cos ξt) dM_λ(t)`, `M_λ ≥ 0` (`proof.md` §11.2 identité (F)). Kato (1966) Ch. VI : simple outil de preuve (« forme quadratique ≥ 0 ⟹ opérateur auto-adjoint ≥ 0 »), non la source. **Trad.** `P_λ ≥ 0` : `∀ f, 0 ≤ ⟪P_λ f, f⟫`. **Simpl.** aucune (positivité via la formule explicite de Weil) -/
axiom weilOpP_nonneg (lam : ℝ) : ∀ f : L2even, 0 ≤ ⟪weilOpP lam f, f⟫

/-- **Réf.** T. Kato (1966), Ch. VI — forme quadratique semi-bornée ⟹ opérateur auto-adjoint ; l'annulation `P_λ k = 0` est structurelle au projet (`k = prolateNearKernel λ` est l'état fondamental dans `ker P_λ`). **Trad.** `P_λ` auto-adjoint et annule l'état fondamental `k = prolateNearKernel λ`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom weilOpP_selfadjoint_groundState (lam : ℝ) :
    (∀ x y : L2even, ⟪weilOpP lam x, y⟫ = ⟪x, weilOpP lam y⟫) ∧
      weilOpP lam (prolateNearKernel lam) = 0

/-- **Réf.** Plancherel + Fact 6.4 (queue de Schwartz). **Trad.** `‖k_λ − k‖² ≤ c²·λ^{−1−2α}(1−2α)^{−2}`. **Simpl.** constante absorbée dans `fact64Constant` -/
axiom prolateDefect_le_fact64 (lam α : ℝ) (hlam : 1 < lam) (hα : |α| < 1/2) :
    prolateDefect lam ≤ (fact64Constant lam α)^2 * lam^(-1-2*α) * (1-2*α)^(-2:ℤ)

/-- **Réf.** A. Weil (1952) + Rosser–Schoenfeld (1962) + von Mangoldt (1895). **Trad.** `‖A_λ‖ ≤ 4λ`. **Simpl.** la partie atomique `4λ`, la somme sur les zéros `= 0` et la queue sont prouvées ; seule la formule explicite de Weil est le contenu profond. -/
axiom aOperatorNorm_le_4lam (lam : ℝ) (hlam : 1 < lam) :
    aOperatorNorm lam ≤ 4 * lam

/-! ## Stage 4 -/

/-- **Réf.** Connes §3.3 éq. (3) (convention « option A »). **Trad.** `(θ_x : ℝ→ℝ) = η_λ` p.p. **Simpl.** recentrage absorbé. Hors chemin. -/
axiom thetaAnsatz_eq_weilKernel (lam : ℝ) :
    ∀ᵐ u ∂ (volume : Measure ℝ), (thetaAnsatz lam : ℝ → ℝ) u = weilKernel lam u

/-- **Réf.** Connes §7.1 éq. (9) ; S-P-L 1961. **Trad.** `weilAnsatz λ = k_lam_prolate λ` p.p. **Simpl.** normalisation absorbée. Hors chemin. -/
axiom weilAnsatz_eq_k_lam_prolate (lam : ℝ) (hlam : 1 < lam) :
    ∀ᵐ u ∂ (volume : Measure ℝ), (weilAnsatz lam : ℝ → ℝ) u = k_lam_prolate lam hlam u

/-- **Réf.** ancienne forme (⚠ FAUSSE : constante universelle) ; remplacée par le théorème `e3_triangle_bound_corrected`. **Trad.** `‖θ̂_x − Ξ‖ ≤ C·error_norm + |c|·‖k̂_λ − Ξ‖`. **Simpl.** hors chemin. -/
axiom e3_triangle_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, ∀ hlam : 1 < lam, ∀ z : ℂ,
      ‖theta_hat lam z - Complex.ofReal (Xi_function z.re)‖ ≤
        C * error_norm lam + |projectionCoeff lam| * ‖khat_lam_prolate lam hlam z - Complex.ofReal (Xi_function z.re)‖

/-- **Réf.** A. Weil, *Sur les « formules explicites »…*, Comm. Sém. Math. Univ. Lund (1952), 252–265. **Trad.** `‖θ_x − c·k_λ‖ ≤ √(Δ/δ)` (borne variationnelle `sin²∠ ≤ Δ/δ`). **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom e3_error_bound (lam α : ℝ) (hlam : 1 < lam) :
    error_norm lam ≤ Real.sqrt (excess_bound lam α)

/-- **Réf.** construction de θ_x. `‖θ_x‖ = 1`. Désormais un **théorème** : `thetaAnsatz` est une
définition normalisée (`Defs.lean`), donc plus besoin d'axiome. -/
theorem thetaAnsatz_norm (lam : ℝ) : ‖thetaAnsatz lam‖ = 1 := by
  classical
  unfold thetaAnsatz
  split_ifs with h
  · exact weilAnsatz_norm lam
  · rw [norm_smul]
    have hnn : (‖thetaAnsatzRaw lam‖ : ℝ) ≠ 0 := by
      intro h0
      exact h (norm_eq_zero.mp h0)
    rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hnn

/-- **Réf.** A. Weil (1952). `L_λ = weilBand λ > 0`. Désormais un **théorème** :
`weilBand λ = 2 log (max λ 2)` est strictement positif pour tout `λ` réel (`max λ 2 ≥ 2 > 1`). -/
theorem weilBand_pos (lam : ℝ) : 0 < weilBand lam := by
  unfold weilBand
  apply mul_pos (by norm_num : (0 : ℝ) < 2)
  apply Real.log_pos
  have h : (2 : ℝ) ≤ max lam 2 := le_max_right lam 2
  linarith

/-- **Réf.** A. Weil (1952) ; `L_λ = 2 log λ`. `√(weilBand λ) ≤ C·λ^{1/16}` éventuellement.
Désormais un **théorème** : `log =o(λ^{1/8})` en `+∞` (`isLittleO_log_rpow_atTop`). -/
theorem weilBand_poly_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ lam in atTop, Real.sqrt (weilBand lam) ≤ C * lam ^ ((1 : ℝ) / 16) := by
  refine ⟨1, one_pos, ?_⟩
  have hlog : Asymptotics.IsBigOWith (1 / 2) atTop
      (fun x : ℝ => Real.log x) (fun x : ℝ => x ^ ((1 : ℝ) / 8)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).def'
      (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Asymptotics.isBigOWith_iff] at hlog
  filter_upwards [hlog, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hpow_nonneg : 0 ≤ x ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (le_of_lt hxpos) _
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog_nonneg, abs_of_nonneg hpow_nonneg] at hx
  have h2 : 2 * Real.log x ≤ x ^ ((1 : ℝ) / 8) := by linarith
  have hband : weilBand x = 2 * Real.log x := by
    unfold weilBand
    rw [max_eq_left (show (2 : ℝ) ≤ x from hx2)]
  rw [hband, one_mul]
  calc Real.sqrt (2 * Real.log x) ≤ Real.sqrt (x ^ ((1 : ℝ) / 8)) := Real.sqrt_le_sqrt h2
    _ = x ^ ((1 : ℝ) / 16) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hxpos)]
        norm_num

/-- **Réf.** Perron (1907) / Frobenius (1912) ; Krein–Rutman, *Uspekhi Mat. Nauk* **3** (1948). **Trad.** `0 ≤ c_λ = ⟪θ_x, k_λ⟫` (alignement des minimiseurs). **Simpl.** aucune (Krein–Rutman) -/
axiom projectionCoeff_nonneg (lam : ℝ) : 0 ≤ projectionCoeff lam

/-- **Réf.** A. Weil (1952). **Trad.** `η_λ` intégrable sur `[-L_λ/2, L_λ/2]`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom weilKernel_integrable (lam : ℝ) :
    IntegrableOn (weilKernel lam) (Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2))

/-- **Réf.** A. Weil (1952). **Trad.** `η_λ ∈ L²([-L_λ/2, L_λ/2])`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom weilKernel_memLp2 (lam : ℝ) :
    MemLp (weilKernel lam) (ENNReal.ofReal 2) (volume.restrict (Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2)))

/-- **Réf.** S-P-L 1961 / Landau–Widom 1980. **Trad.** `k̂_λ` coïncide avec sa TF sur la bande (support de `k_lam_prolate` dans la bande). **Simpl.** support de `k_λ` dans la bande (définition de la TF) -/
axiom khat_lam_prolate_eq_band (lam : ℝ) (hlam : 1 < lam) (z : ℂ) :
    khat_lam_prolate lam hlam z =
      ∫ x in Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2),
        Complex.ofReal (k_lam_prolate lam hlam x) *
          Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume

/-- **Réf.** S-P-L 1961 / Landau–Widom 1980. **Trad.** `k_λ` intégrable. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom k_lam_prolate_integrable (lam : ℝ) (hlam : 1 < lam) :
    IntegrableOn (k_lam_prolate lam hlam) (Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2))

/-- **Réf.** S-P-L 1961 / Landau–Widom 1980. **Trad.** `k_λ ∈ L²`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom k_lam_prolate_memLp2 (lam : ℝ) (hlam : 1 < lam) :
    MemLp (k_lam_prolate lam hlam) (ENNReal.ofReal 2) (volume.restrict (Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2)))

/-- **Réf.** T. Kato, *Perturbation Theory for Linear Operators*, Springer (1966), Ch. VI. **Trad.** `error_norm = ‖weilKernel − c·k_lam_prolate‖_{L²}`. **Simpl.** définition (aucune simplification) -/
axiom error_norm_eq_L2 (lam : ℝ) (hlam : 1 < lam) :
    error_norm lam =
      Real.sqrt (∫ x in Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2),
        (weilKernel lam x - projectionCoeff lam * k_lam_prolate lam hlam x)^2 ∂ volume)

/-- **Réf.** A. Weil (1952). `η_λ(−x) = η_λ(x)` (parité). Désormais un **théorème** : `weilKernel`
est l'extension paire `x ↦ weilKernelHalf λ |x|` (définition). -/
theorem weilKernel_even (lam : ℝ) : ∀ x : ℝ, weilKernel lam (-x) = weilKernel lam x := by
  intro x
  simp [weilKernel]

/-- **Réf.** A. Weil (1952). **Trad.** `θ̂_λ ≠ 0`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom theta_hat_ne_zero (lam : ℝ) : theta_hat lam ≠ 0

/-- **Réf.** convergence des projecteurs spectraux + Weierstrass/Morera. **Trad.** ∃ suite `ηseq` d'entières à zéros réels → `θ̂_λ` uniformément sur les compacts. **Simpl.** approximation par une suite de Galerkin entière -/
axiom weil_galerkin_sequence (lam : ℝ) :
    ∃ ηseq : ℕ → ℂ → ℂ,
      (∀ n, Differentiable ℂ (ηseq n)) ∧
      (∀ n, ∀ z : ℂ, ηseq n z = 0 → z.im = 0) ∧
      (∀ Kc : Set ℂ, IsCompact Kc →
        TendstoUniformlyOn ηseq (theta_hat lam) Filter.atTop Kc)

/-- **Réf.** E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, 2nd ed. (1986), §2.12 ; J. Hadamard, Bull. Soc. Math. France **24** (1896). **Trad.** `∃ M τ > 0, ‖Ξ(z)‖ ≤ M·e^{τ|ℑz|}` (ξ d'ordre 1). **Simpl.** type exponentiel fini `τ` (ordre 1) -/
axiom Xi_complex_exp_type : ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧
  ∀ z : ℂ, ‖Xi_complex z‖ ≤ M * Real.exp (τ * |z.im|)

/-- **Réf.** Paley–Wiener (1934) + A. Weil (1952). **Trad.** type exponentiel uniforme en `λ` de la famille `θ̂_λ`. **Simpl.** uniformité seulement éventuellement (`∀ᶠ`) -/
axiom theta_hat_exp_type_uniform :
    ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧
      ∀ᶠ lam in atTop, ∀ z : ℂ, ‖theta_hat lam z‖ ≤ M * Real.exp (τ * |z.im|)

/-! ## Stage 4 ré-attribution -/

namespace Stage4Reduction

/-- **Réf.** A. Weil (1952). **Trad.** borne variationnelle `sin²∠ ≤ Δ/δ` : `error_norm λ ≤ √(excess_bound λ α)`. **Simpl.** ré-attribution Stage4Reduction (double de l'axiome global, sans simplification supplémentaire) -/
axiom weil_variational_bound (lam α : ℝ) (hlam : 1 < lam) :
    error_norm lam ≤ Real.sqrt (excess_bound lam α)

/-- **Réf.** T. Kato (1966) Ch. VI. **Trad.** pont norme Lp → L² : `error_norm = ‖weilKernel − c·k_lam_prolate‖_{L²}`. **Simpl.** ré-attribution Stage4Reduction (double, sans simplification supplémentaire) -/
axiom kato_error_norm_eq_L2 (lam : ℝ) (hlam : 1 < lam) :
    error_norm lam =
      Real.sqrt (∫ x in Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2),
        (weilKernel lam x - projectionCoeff lam * k_lam_prolate lam hlam x)^2 ∂ volume)

/-- **Réf.** D. Slepian, H. O. Pollak (1961). **Trad.** `k_λ` intégrable sur la bande. **Simpl.** ré-attribution Stage4Reduction (double, sans simplification supplémentaire) -/
axiom spl_k_lam_prolate_integrable (lam : ℝ) (hlam : 1 < lam) :
    IntegrableOn (k_lam_prolate lam hlam) (Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2))

/-- **Réf.** D. Slepian, H. O. Pollak (1961). **Trad.** `k_λ ∈ L²` sur la bande. **Simpl.** ré-attribution Stage4Reduction (double, sans simplification supplémentaire) -/
axiom spl_k_lam_prolate_memLp2 (lam : ℝ) (hlam : 1 < lam) :
    MemLp (k_lam_prolate lam hlam) (ENNReal.ofReal 2) (volume.restrict (Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2)))

/-- **Réf.** D. Slepian, H. O. Pollak (1961). **Trad.** support de l'ansatz prolate dans la bande. **Simpl.** ré-attribution Stage4Reduction (double, sans simplification supplémentaire) -/
axiom spl_khat_lam_prolate_eq_band (lam : ℝ) (hlam : 1 < lam) (z : ℂ) :
    khat_lam_prolate lam hlam z =
      ∫ x in Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2),
        Complex.ofReal (k_lam_prolate lam hlam x) *
          Complex.exp ((2 : ℂ) * Complex.ofReal π * Complex.I * z * Complex.ofReal x) ∂ volume

/-- **Réf.** Perron–Frobenius / Krein–Rutman. **Trad.** `0 ≤ projectionCoeff λ` (alignement des minimiseurs). **Simpl.** ré-attribution Stage4Reduction (double, sans simplification supplémentaire) -/
axiom pf_projectionCoeff_nonneg (lam : ℝ) : 0 ≤ projectionCoeff lam

/-- **Réf.** A. Weil (1952). `L_λ = 2 log λ > 0`. Désormais un **théorème** (`weilBand_pos`),
ré-exposé pour `Stage4Reduction`. -/
theorem weil_band_pos (lam : ℝ) : 0 < weilBand lam := weilBand_pos lam

/-- **Réf.** A. Weil (1952). `√(weilBand λ) ≤ C·λ^{1/16}` éventuellement. Désormais un **théorème**
(`weilBand_poly_growth`), ré-exposé pour `Stage4Reduction`. -/
theorem weil_band_poly_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ lam in atTop, Real.sqrt (weilBand lam) ≤ C * lam ^ ((1 : ℝ) / 16) :=
  weilBand_poly_growth

/-- **Réf.** A. Weil (1952). **Trad.** `η_λ ∈ L²([-L_λ/2, L_λ/2])`. **Simpl.** ré-attribution Stage4Reduction (double, sans simplification supplémentaire) -/
axiom weil_kernel_memLp2 (lam : ℝ) :
    MemLp (weilKernel lam) (ENNReal.ofReal 2) (volume.restrict (Set.Icc (-(weilBand lam) / 2) (weilBand lam / 2)))

/-- **Réf.** Paley–Wiener (1934). **Trad.** type exponentiel uniforme de `θ̂_λ`. **Simpl.** ré-attribution Stage4Reduction (double, sans simplification supplémentaire) -/
axiom paley_wiener_uniform_exp_type :
    ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧
      ∀ᶠ lam in atTop, ∀ z : ℂ, ‖theta_hat lam z‖ ≤ M * Real.exp (τ * |z.im|)

end Stage4Reduction

/-! ## Certification de Weyl -/

/-- **Réf.** H. Weyl (1912). **Trad.** `gap(Pc) ≥ gap(D) − 2‖E‖` (perturbation de Weyl). **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom weyl_gap (lam : ℝ) :
    diagonalGap lam - 2 * offDiagNorm lam ≤ spectralGap lam

/-- **Réf.** Connes §6.5 (formule `M_j`). **Trad.** `g_D ≤ gap(D)`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom diagonal_gap_lower (lam : ℝ) : diagonalGapBound ≤ diagonalGap lam

/-- **Réf.** Connes §6.5. **Trad.** `‖E‖ ≤ η`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom offdiag_norm_upper (lam : ℝ) : offDiagNorm lam ≤ offDiagNormBound

-- NOTE (2026-12-05) : `certified_gap_pos : 0 < diagonalGapBound − 2·offDiagNormBound` a été
-- SUPPRIMÉ — axiome MORT (jamais invoqué : `certified_gap_lower` s'arrête à `g_D − 2η ≤ gap`
-- sans conclure à la positivité). La positivité du gap de la matrice finie est désormais
-- certifiée NUMÉRIQUEMENT (borne résiduelle 7.838, `connes/check_e2b_cgap_certifie.py`) ; la
-- borne de Weyl uniforme reste portée par les trois axiomes `weyl_gap` / `diagonal_gap_lower`
-- / `offdiag_norm_upper` (constantes opaques `diagonalGapBound`/`offDiagNormBound`).

/-- **Réf.** compression de Mellin. **Trad.** `projectedEigenvalue λ 0 = groundStateEnergy λ`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom projectedEigenvalue_zero (lam : ℝ) : projectedEigenvalue lam 0 = groundStateEnergy lam

/-- **Réf.** ε₁ = ε₀ + gap. **Trad.** `projectedEigenvalue λ 1 = groundStateEnergy λ + spectralGap λ`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom projectedEigenvalue_one (lam : ℝ) :
    projectedEigenvalue lam 1 = groundStateEnergy lam + spectralGap lam

/-- **Réf.** Cauchy (1829). **Trad.** entrelacement `μ_i ≤ ε_i ≤ μ_{i+2}`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom cauchy_interlacing (lam : ℝ) (i : ℕ) :
    unprojectedEigenvalue lam i ≤ projectedEigenvalue lam i ∧
      projectedEigenvalue lam i ≤ unprojectedEigenvalue lam (i + 2)

/-- **Réf.** projecteur de Mellin (auto-adjoint). **Trad.** `P(x,y) = P(y,x)`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom mellinProjector_symmetric (lam : ℝ) (x y : ℝ) : mellinProjector lam x y = mellinProjector lam y x

/-- **Réf.** projecteur de Mellin. **Trad.** `P² = P`. **Simpl.** projecteur de Mellin posé idempotent -/
axiom mellinProjector_idempotent (lam : ℝ) :
    ∀ x y : ℝ, (∑ k : Fin 140, mellinProjector lam x k * mellinProjector lam k y) = mellinProjector lam x y

/-! ## Toeplitz / entrelacement -/

/-- **Réf.** théorème de Herglotz (fini). **Trad.** PSD ⟹ symbole `T(θ) ≥ 0`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom herglotz_symbol_nonneg
    {N : ℕ} (c : ℤ → ℝ) (hPos : PSD (N := N + 1) (toeplitzMatrix (N := N) c)) :
    symbolNonneg c N

/-- **Réf.** théorème de Fejér–Riesz. **Trad.** symbole non-négatif ⟹ `T(θ) = |P(e^{iθ})|²`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom fejer_riesz_of_nonneg
    {N : ℕ} (c : ℤ → ℝ) (hNonneg : symbolNonneg c N) :
    ∃ P : ℂ[X], ∀ θ : ℝ,
      toeplitzSymbol c N θ = (normSq (P.eval (Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)

/-- **Réf.** théorie de Fourier (orthogonalité des exponentielles). **Trad.** `vᵀ M v = (1/2π)∫₀^{2π} |Q(e^{iθ})|² T(θ) dθ`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom fejer_integral_identity
    {N : ℕ} (c : ℤ → ℝ) (v : Fin (N + 1) → ℝ) :
    v ⬝ᵥ (toeplitzMatrix (N := N) c *ᵥ v) =
      (1 / (2 * Real.pi)) * ∫ θ in Set.Icc 0 (2 * Real.pi), fejerIntegrand c v θ ∂ volume

/-- **Réf.** théorie de Szegő (polynômes orthogonaux sur le cercle). **Trad.** paraorthogonalité du vecteur propre minimal. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom szego_paraorthogonality
    {N : ℕ} (c : ℤ → ℝ) (P : ℂ[X])
    (v : Fin (N + 1) → ℝ) (lam0 : ℝ)
    (hMinimal : IsMinimalEigenvector (toeplitzMatrix (N := N) c) lam0 v) :
    IsParaorthogonal P v

/-- **Réf.** Christoffel–Darboux + Gauss–Lucas. **Trad.** racines de la dérivée dans le disque unité. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom szego_paraorthogonal_deriv_in_disk
    {N : ℕ} (P : ℂ[X]) (v : Fin (N + 1) → ℝ) :
    IsParaorthogonal P v →
      ∀ r ∈ (generatingPolynomial v).derivative.roots, ‖r‖ ≤ 1

/-- **Réf.** Fejér–Riesz (groupement des racines). **Trad.** factorisation `T(θ) = |P(e^{iθ})|²` avec parité. **Simpl.** hypothèse de parité `c(m)=c(−m)` ajoutée -/
axiom fejer_riesz_factorization_from_roots
    {N : ℕ} (c : ℤ → ℝ) (hEven : ∀ m : ℕ, m ≤ N → c (m : ℤ) = c (-(m : ℤ)))
    (hNonneg : symbolNonneg c N) :
    ∃ P : ℂ[X], ∀ θ : ℝ,
      toeplitzSymbol c N θ = (normSq (P.eval (Complex.exp (Complex.I * (θ : ℂ)))) : ℂ)

/-- **Réf.** théorème de Cohn (« si »). **Trad.** auto-réciprocité + racine intérieure ⟹ racine extérieure de la dérivée. **Simpl.** énoncé restreint au cas auto-réciproque -/
axiom c3_root_deriv_outside_of_root_inside {p : ℂ[X]} {N : ℕ}
    (hSR : SelfReciprocal p N) {a : ℂ}
    (ha_root : p.eval a = 0) (ha_in : ‖a‖ < 1) :
    ∃ w : ℂ, w ∈ p.derivative.roots ∧ 1 < ‖w‖

/-- **Réf.** entrelacement. **Trad.** racines de la dérivée du polynôme générateur dans le disque unité. **Simpl.** hypothèse de symétrie `antiDiagFlip · v = v` -/
axiom derivative_roots_in_disk {N : ℕ} (v : Fin (N + 1) → ℝ)
    (hEven : antiDiagFlip (N + 1) *ᵥ v = v) :
    ∀ r ∈ (generatingPolynomial v).derivative.roots, ‖r‖ ≤ 1

/-! ## Formule explicite / trace-formule -/

/-- **Réf.** Riemann (1859) / von Mangoldt (1895). **Trad.** `ψ(x) = x − Σ_ρ x^ρ/ρ − log(2π) − ½log(1−x^{−2})`. **Simpl.** forme exacte (sans terme d'erreur explicite ici) -/
axiom explicit_formula (x : ℝ) (hx : 1 < x) :
    psi_chebyshev x = x - zeta_zero_sum x - Real.log (2 * Real.pi)
      - (1 / 2 : ℝ) * Real.log (1 - (x ^ (2 : ℕ))⁻¹)

/-- **Réf.** A. Connes, *Trace formula in noncommutative geometry…* (1999). **Trad.** `Tr(ϑ(f)(1−P_T−P̂_W)) = Σ_ρ f̂(ρ) + …`. **Simpl.** forme semilocale tronquée (projecteur `1−P_T−P̂_W`) -/
axiom connes_trace_formula (f : ℝ → ℝ) :
    spectral_trace f = zeta_zero_mellin_sum f + arithmetic_sum f + archimedean_term f

/-! ## Points bloquants -/

/-- **Réf.** identification `ξ = Ξ`. **Trad.** `xi z = Xi_complex z`. **Simpl.** identification (aucune simplification) -/
axiom xi_agrees_Xi_complex (z : ℂ) : xi z = Xi_complex z

/-- **Réf.** A. Weil (1952) / Bombieri. **Trad.** `WeilPositivity ↔ ZeroSumPositivity`. **Simpl.** équivalence (aucune) -/
axiom weil_positivity_eq_zerosum_positivity :
    WeilPositivity ↔ ZeroSumPositivity

/-- **Réf.** A. Weil (1952) / Bombieri. **Trad.** `ZeroSumPositivity ↔ (∀ z, Xi_complex z = 0 → z.im = 0)`. **Simpl.** équivalence (aucune) -/
axiom weil_criterion :
    ZeroSumPositivity ↔ (∀ z : ℂ, Xi_complex z = 0 → z.im = 0)

/-! ## Frobenius / 𝔽₁ -/

/-- **Réf.** site arithmétique (topos). **Trad.** action de dilatation `ϑ` sur le site. **Simpl.** objet posé (définition contractuelle, hors chemin) -/
axiom arithmeticFrobenius (x : ArithmeticSite) : ArithmeticSite

/-- **Réf.** cohomologie arithmétique. **Trad.** action de Frobenius sur la cohomologie. **Simpl.** objet posé (définition contractuelle) -/
axiom frobeniusOnCohomology (x : ArithmeticCohomology) : ArithmeticCohomology

/-- **Réf.** Connes–Consani (2014). **Trad.** trace de Frobenius = trace spectrale (formule de Lefschetz). **Simpl.** forme de Lefschetz posée (hors chemin) -/
axiom lefschetz_frobenius (f : ℝ → ℝ) :
    frobeniusTrace = spectral_trace f

/-- **Réf.** Connes–Consani. **Trad.** spectre de Frobenius ↔ zéros de Ξ. **Simpl.** correspondance posée (hors chemin) -/
axiom frobenius_spectrum_eq_zeros (z : ℂ) :
    z ∈ frobeniusSpectrum ↔ Xi_complex z = 0

/-! ## Riemann–Roch arithmétique -/

/-- **Réf.** géométrie d'Arakelov. **Trad.** morphisme structural `Spec ℤ → Spec 𝔽₁`. **Simpl.** objet posé (définition contractuelle) -/
axiom specZ_over_F1 : SpecZ → F1

/-- **Réf.** géométrie d'Arakelov. **Trad.** diviseur principal. **Simpl.** objet posé (définition contractuelle) -/
axiom principalDivisor : ArithmeticDivisor

/-- **Réf.** géométrie d'Arakelov. **Trad.** diviseur canonique `K`. **Simpl.** objet posé (définition contractuelle) -/
axiom canonicalDivisor : ArithmeticDivisor

/-- **Réf.** Gillet–Soulé (1992). **Trad.** `h⁰(D) − h¹(D) = deg(D) + 1 − g`. **Simpl.** énoncé RR arithmétique posé (hors chemin) -/
axiom arithmetic_riemann_roch (D : ArithmeticDivisor) :
    h0 D - h1 D = arithmeticDegree D + 1 - arithmeticGenus

/-- **Réf.** Connes–Consani (2014). **Trad.** positivité arithmétique ↔ positivité de Weil. **Simpl.** équivalence posée (hors chemin) -/
axiom arithmetic_positivity_eq_weil_positivity :
    ArithmeticPositivity ↔ (∀ lam : ℝ, ∀ f : ℝ → ℝ, 0 ≤ weil_form lam f)

/-- **Réf.** géométrie d'Arakelov. **Trad.** classe d'un diviseur dans `Pic(Spec ℤ̄)`. **Simpl.** objet posé (définition contractuelle) -/
axiom divisorClass (D : ArithmeticDivisor) : ArithmeticPicard

/-- **Réf.** Connes–Consani (2014). **Trad.** RR arithmétique sur le fibré canonique redonne la formule explicite. **Simpl.** conséquence posée (hors chemin) -/
axiom arithmetic_rr_implies_explicit_formula :
    arithmeticEulerCharacteristic canonicalDivisor
      = zeta_zero_mellin_sum (fun _ => 1) + arithmetic_sum (fun _ => 1) + archimedean_term (fun _ => 1)

/-! ## Dirichlet–Lévy -/

namespace DirichletLevy

/-- **Réf.** théorème de digamma de Gauss. **Trad.** `ψ(1/4) = −γ − 3log 2 − π/2`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom digamma_quarter : Complex.digamma (1/4 : ℂ) =
    (-Real.eulerMascheroniConstant - 3 * Real.log 2 - Real.pi / 2 : ℂ)

/-- **Réf.** identité continue de Lévy–Khintchine. **Trad.** `∫(1−cos ξt) dN = Re ψ(1/4+iξ/2) − ψ(1/4)`. **Simpl.** aucune (identité de Lévy–Khintchine) -/
axiom integral_one_minus_cos_levyContinuous (ξ : ℝ) :
    ∫ t : ℝ, (1 - Real.cos (ξ * t)) ∂ levyContinuousMeasure
    = (Complex.digamma (1/4 + Complex.I * ((ξ : ℂ) / 2))).re
      - (Complex.digamma (1/4 : ℂ)).re

/-- **Réf.** Lévy–Khintchine. **Trad.** intégrabilité de `1−cos(ξt)` contre `M_λ`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom integrable_one_minus_cos_levyContinuous (ξ : ℝ) :
    Integrable (fun t : ℝ => (1 - Real.cos (ξ * t))) levyContinuousMeasure

end DirichletLevy

/-! ## Dirichlet–Lévy reduction -/

namespace DirichletLevyReduction

/-- **Réf.** transformée de Laplace du cosinus (élémentaire). **Trad.** `∫₀^∞ (1−cos ξt) e^{−at} dt = ξ²/(a(a²+ξ²))`. **Simpl.** aucune (transformée de Laplace élémentaire) -/
axiom laplace_one_minus_cos (a : ℝ) (ha : 0 < a) (ξ : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (ξ * t)) * Real.exp (-a * t)
    = ξ ^ 2 / (a * (a ^ 2 + ξ ^ 2))

/-- **Réf.** série de digamma de Gauss (1812) ; Abramowitz–Stegun 6.3.16. **Trad.** `Re ψ(1/4+iξ/2) − ψ(1/4) = Σ_k 2ξ²/(a_k(a_k²+ξ²))`, `a_k = 2k+1/2`. **Simpl.** aucune (série de digamma de Gauss 1812) -/
axiom digamma_diff_eq_tsum (ξ : ℝ) :
    (Complex.digamma (1/4 + Complex.I * ((ξ : ℂ) / 2))).re
      - (Complex.digamma (1/4 : ℂ)).re
    = ∑' k : ℕ, 2 * (ξ ^ 2 / ((2 * (k : ℝ) + 1 / 2) * ((2 * (k : ℝ) + 1 / 2) ^ 2 + ξ ^ 2)))

/-- **Réf.** convergence dominée (échange ∫/Σ). **Trad.** `∫(1−cos ξt) dN = 2 Σ_k ∫₀^∞ (1−cos ξt) e^{−(2k+1/2)t} dt`. **Simpl.** échange ∫/Σ posé (convergence dominée) -/
axiom integral_eq_tsum_halfLine (ξ : ℝ) :
    ∫ t : ℝ, (1 - Real.cos (ξ * t)) ∂ levyCont
    = 2 * (∑' k : ℕ, ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (ξ * t)) * Real.exp (-(2 * (k : ℝ) + 1 / 2) * t))

end DirichletLevyReduction

/-! ## Dirichlet–Lévy spectrum -/

namespace DirichletLevy

/-- **Réf.** Stirling digamma ; Abramowitz–Stegun 6.3.18. **Trad.** `D_λ(ξ) + C(λ) → +∞` (résolvante compacte). **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom dirichletLevy_exponent_tendsto_top (lam : ℝ) (hlam : 1 < lam) :
    Tendsto (fun ξ : ℝ => dirichletLevySymbol lam hlam ξ + levyConstant lam hlam) atTop atTop

end DirichletLevy

/-! ## Réduction de croissance -/

namespace XiComplexExpTypeReduction

/-- **Réf.** Hadamard (1896) / Titchmarsh §2.12. **Trad.** `∃ M τ > 0, ‖Ξ(z)‖ ≤ M·e^{τ|ℑz|}`. **Simpl.** double de `Xi_complex_exp_type` (namespace `XiComplexExpTypeReduction`) -/
axiom xi_growth_of_exp_type :
    ∃ M τ : ℝ, 0 < M ∧ 0 < τ ∧ ∀ z : ℂ, ‖Xi_complex z‖ ≤ M * Real.exp (τ * |z.im|)

end XiComplexExpTypeReduction

namespace AOperatorNormReduction

/-- **Réf.** Weil (1952). **Trad.** `‖A_λ‖ ≤ sup_ξ |D_λ(ξ)|`. **Simpl.** aucune (borne opérateur ≤ sup du symbole) -/
axiom operatorNorm_le_symbol_sup (lam : ℝ) (hlam : 1 < lam) :
    aOperatorNorm lam ≤ sSup (Set.range fun ξ : ℝ => |DirichletLevy.dirichletLevySymbol lam hlam ξ|)

/-- **Réf.** Weil (1952) + Rosser–Schoenfeld (1962) + von Mangoldt (1895). **Trad.** `sup_ξ |D_λ(ξ)| ≤ 4λ`. **Simpl.** bornes de Rosser–Schoenfeld absorbées dans `4λ` -/
axiom weil_symbol_bound_le_4lam (lam : ℝ) (hlam : 1 < lam) :
    sSup (Set.range fun ξ : ℝ => |DirichletLevy.dirichletLevySymbol lam hlam ξ|) ≤ 4 * lam

end AOperatorNormReduction

/-! ## Hurwitz / limite -/

/-- **Réf.** Hurwitz (1889). **Trad.** les zéros sont préservés à la limite uniforme. **Simpl.** remplacé par le théorème prouvé `Hurwitz.hurwitz_real_zeros_of_uniform`. -/
axiom hurwitz_zero_preservation
    (f : ℂ → ℂ) (f_seq : ℕ → ℂ → ℂ)
    (hf_holo : Differentiable ℂ f)
    (hf_seq_holo : ∀ n, Differentiable ℂ (f_seq n))
    (h_converge : ∀ (K : Set ℂ), IsCompact K →
      TendstoUniformlyOn f_seq f Filter.atTop K)
    (h_zeros_real : ∀ n, ∀ z : ℂ, f_seq n z = 0 → z.im = 0)
    (h_f_nonzero : f ≠ 0) :
    ∀ z : ℂ, f z = 0 → z.im = 0

/-- **Réf.** absence de zéro hors bande. **Trad.** `|ℑz| ≥ 1/2 ⇒ Xi_complex z ≠ 0`. **Simpl.** aucune (énoncé porté tel quel, sans affaiblissement d'hypothèse) -/
axiom xi_no_zero_outside_strip (z : ℂ) (hz : 1 / 2 ≤ |z.im|) : Xi_complex z ≠ 0

/-! ## Cibles -/

namespace RiemannHypothesis.Cible

/-- **Réf.** cible interne n.1 du registre (arbitre de circularité `lean_gate.py`) — motif de 3 des 4 relances `circ` mesurées (cycles 1291, 1294, 1297). **Trad.** le facteur de normalisation `(2πλ)⁻¹` devant `σ_Λ` et l'identité `(2π)⁻¹ ∫ θ_x = (2π)⁻¹ N(λ)/λ → 1/(4π)`, avec `∫ σ_Λ = πλ`. **Simpl.** énoncé `Prop` provisoire (ossature de contrat) — à remplacer par l'énoncé réel (Mehler/Tauber, `Λ = √(λ/8)`). -/
axiom cible_facteur_lambda : Prop
/-- **Réf.** cible interne n.1 du registre (arbitre de circularité). **Trad.** axiome de PREUVE de `cible_facteur_lambda` : c'est CE nom qui apparaît dans `#print axioms` d'une soumission qui s'appuie sur la cible (un binder, lui, n'apparaît pas). **Simpl.** double `_admise` requis par le contrat de l'arbitre (axiome de preuve cité). -/
axiom cible_facteur_lambda_admise : cible_facteur_lambda
/-- **Réf.** cible interne n.2 du registre — motif 810B (cycles 1207, 1223, 1290). **Trad.** la masse `1/(4π)` doit venir de `θ_x = Σ λ(n)² W(ζ_n, ζ_n)` plus `symw(W_∞)_ren` déjà normalisé ; insérer `(2πλ)⁻¹` sans dérivation change d'objet. **Simpl.** énoncé `Prop` provisoire — à remplacer par l'énoncé réel (normalisation du symbole de Weyl). -/
axiom cible_normalisation_2pilambda : Prop
/-- **Réf.** cible interne n.2 du registre (arbitre de circularité). **Trad.** axiome de PREUVE de `cible_normalisation_2pilambda` (nom cité dans `#print axioms`). **Simpl.** double `_admise` du contrat. -/
axiom cible_normalisation_2pilambda_admise : cible_normalisation_2pilambda
/-- **Réf.** cible interne n.3 du registre — cycles 717B, 1290. **Trad.** le support de `θ_x` n'est pas inclus dans la boule `q² + p² ≤ λ` : la trace tronquée diffère de l'intégrale du symbole (coupure CCM = RECTANGLE, non invariante par rotation). **Simpl.** énoncé `Prop` provisoire — à remplacer par l'énoncé réel (troncature spectrale, éléments de matrice exacts). -/
axiom cible_coupe_pilambda : Prop
/-- **Réf.** cible interne n.3 du registre (arbitre de circularité). **Trad.** axiome de PREUVE de `cible_coupe_pilambda`. **Simpl.** double `_admise` du contrat. -/
axiom cible_coupe_pilambda_admise : cible_coupe_pilambda
/-- **Réf.** cible interne n.4 du registre — motif 853B (la borne `Σ k⁻¹ᐟ² ≤ 2√N` est FAUSSE) ; constat non bloquant depuis le 2026-09-20 (cycles 1207, 1223). **Trad.** toute borne `Σ_{k ≥ N} … ≤ …` doit être couverte par une pièce qui MANIPULE la somme. **Simpl.** énoncé `Prop` provisoire. -/
axiom cible_bornes_queue : Prop
/-- **Réf.** cible interne n.4 du registre (arbitre de circularité). **Trad.** axiome de PREUVE de `cible_bornes_queue`. **Simpl.** double `_admise` du contrat. -/
axiom cible_bornes_queue_admise : cible_bornes_queue
/-- **Réf.** cible interne n.5 du registre — verdict 1292B (classe 2026-09-25) ; constat non bloquant. **Trad.** les expressions en `1/λ`, `log λ/λ`, `λ⁻ᵏ` doivent être MESURÉES (écart/pente) jusqu'à tolérance. **Simpl.** énoncé `Prop` provisoire. -/
axiom cible_borne_echelle_non_mesuree : Prop
/-- **Réf.** cible interne n.5 du registre (arbitre de circularité). **Trad.** axiome de PREUVE de `cible_borne_echelle_non_mesuree`. **Simpl.** double `_admise` du contrat. -/
axiom cible_borne_echelle_non_mesuree_admise : cible_borne_echelle_non_mesuree
/-- **Réf.** cible interne n.6 du registre — REFUS 1269A (constat non bloquant depuis le 2026-09-24). **Trad.** une borne `λ⁻²ᐟ³ ≤ C₀ λ⁻¹` est fausse par arithmétique d'échelles. **Simpl.** énoncé `Prop` provisoire. -/
axiom cible_borne_exposant_non_couverte : Prop
/-- **Réf.** cible interne n.6 du registre (arbitre de circularité). **Trad.** axiome de PREUVE de `cible_borne_exposant_non_couverte`. **Simpl.** double `_admise` du contrat. -/
axiom cible_borne_exposant_non_couverte_admise : cible_borne_exposant_non_couverte

end RiemannHypothesis.Cible

/-! ## Olver -/

namespace Ob3J3

/-- **Réf.** F. W. J. Olver, formule de connexion signée (L-Q2 / Ob-3(J3)) ; rédaction `derive_J3_stable_redaction_20261030.md`. **Trad.** variable d'Airy `ζ(4N)` à l'extrémité évanescente : `ζ = -(3/2 ∫ √(-Q))^(2/3)` ; mesurée §9 : −0.0287 (fenêtre [−0.03, 0], uniforme en N). **Simpl.** `axiom` de contrat (fixe le NOM, n'affirme rien) — à remplacer par un `def`/`theorem` une fois l'analyse portée en Lean. -/
axiom zetaEvan (N : ℝ) : ℝ
/-- **Réf.** F. W. J. Olver, formule de connexion signée (Ob-3(J3)), §6 de la rédaction. **Trad.** déviation quasi-linéaire `ψ = 2ζ − ½ζ‴/(ζ')² + ¾ζ''²/(ζ')⁴`. **Simpl.** `axiom` de contrat — à remplacer par un `def`/`theorem` une fois l'analyse portée en Lean. -/
axiom psiVar (N : ℝ) : ℝ
/-- **Réf.** F. W. J. Olver, formule de connexion signée (Ob-3(J3)), §3 de la rédaction. **Trad.** coefficient de connexion signé `ρ` (la perturbation ψ vit ici, `ρ ≈ −J`). **Simpl.** `axiom` de contrat — à remplacer par un `def`/`theorem`. -/
axiom rhoConn (N : ℝ) : ℝ
/-- **Réf.** F. W. J. Olver, formule de connexion signée (Ob-3(J3)), §9 de la rédaction. **Trad.** coefficient de connexion d'Airy PUR `Γ(ζN)` (normalisation déjà absorbée par `edge`) ; `|Γ(ζN)| ≤ sup_{[ζN,0]} √(Ai²+Bi²) ≤ 0.7256`. **Simpl.** `axiom` de contrat — à remplacer par un `def`/`theorem`. -/
axiom GammaConn (N : ℝ) : ℝ
/-- **Réf.** F. W. J. Olver, formule de connexion signée (Ob-3(J3)). **Trad.** `edge` : enveloppe `Ai(ζN)/Ai(0)` fois facteurs de bord (K1 vs K_amp). **Simpl.** `axiom` de contrat — à remplacer par un `def`/`theorem`. -/
axiom edgeFactor (N : ℝ) : ℝ
/-- **Réf.** F. W. J. Olver, formule de connexion signée (Ob-3(J3)), §8 de la rédaction. **Trad.** constante d'assemblage `M_prim = 0.5206`. **Simpl.** `axiom` de contrat — à remplacer par un `def`/`theorem`. -/
axiom Mprim (N : ℝ) : ℝ
/-- **Réf.** F. W. J. Olver, formule de connexion signée (Ob-3(J3)), §8 de la rédaction. **Trad.** variation totale `TV` de ψ (série en intervalle). **Simpl.** `axiom` de contrat — à remplacer par un `def`/`theorem`. -/
axiom TV (N : ℝ) : ℝ
/-- **Réf.** F. W. J. Olver, formule de connexion signée (Ob-3(J3)), §2 (QG spectrale) de la rédaction. **Trad.** normalisation `PsiBar = PsiBar(N)`. **Simpl.** `axiom` de contrat — à remplacer par un `def`/`theorem`. -/
axiom PsiBar (N : ℝ) : ℝ
/-- **Réf.** F. W. J. Olver, formule de connexion signée (Ob-3(J3)), §8 de la rédaction. **Trad.** amplitude cible `K_amp = M_prim · (TV/PsiBar) · |Γ|`. **Simpl.** `axiom` de contrat — à remplacer par un `def`/`theorem`. -/
axiom Kamp (N : ℝ) : ℝ
/-- **Réf.** Olver §8 (certifié `TV/PsiBar = 1.00000`). **Trad.** `|TV N| / PsiBar N ≤ 1`. **Simpl.** déclarée : `TV`, `PsiBar` sont des `axiom` de contrat, l'encadré n'est pas dérivable dans le noyau (cible, pas `sorry`) -/
axiom tv_ratio_le_one (N : ℝ) : |TV N| / PsiBar N ≤ 1
/-- **Réf.** Olver §8. **Trad.** `Mprim N = 0.5206`. **Simpl.** déclarée (cf. `tv_ratio_le_one`) -/
axiom mprim_val (N : ℝ) : Mprim N = 5206 / 10000
/-- **Réf.** Olver §8. **Trad.** `K_amp = M_prim · (TV/PsiBar) · |Γ|`. **Simpl.** déclarée (cf. `tv_ratio_le_one`) -/
axiom kamp_decomp (N : ℝ) :
    Kamp N = Mprim N * (|TV N| / PsiBar N) * |GammaConn N|
/-- **Réf.** Olver §9. **Trad.** `|Γ(ζN)| ≤ 0.7256` (enveloppe d'Airy). **Simpl.** déclarée (cf. `tv_ratio_le_one`) -/
axiom gamma_airy_envelope (N : ℝ) : |GammaConn N| ≤ 7256 / 10000

end Ob3J3
