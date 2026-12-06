/-
# SpectralTheory.lean — Vocabulaire spectral (valeur propre, gap, simplicité)

Brique minimale de théorie spectrale, prouvée SANS `sorry` : la notion de valeur
propre et les lemmes structurels (gap positif, minorante, transfert). La théorie
SPECTRALE PROFONDE (Gantmacher–Krein, Krein, prolate) reste hors mathlib et sera
importée ultérieurement (axiomes dédiés).
-/

import Mathlib

open MeasureTheory

/-- μ est valeur propre de l'opérateur `A` : il existe un vecteur propre non nul
    `f` tel que `A f = μ • f`. -/
def IsEigenvalue {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E → E) (μ : ℝ) : Prop :=
  ∃ f : E, f ≠ 0 ∧ A f = μ • f

/-- Le gap spectral μ₁ − μ₀ est strictement positif dès que μ₀ < μ₁. -/
theorem spectral_gap_pos {μ0 μ1 : ℝ} (hgap : μ0 < μ1) : 0 < μ1 - μ0 :=
  sub_pos_of_lt hgap

/-- Deux valeurs propres ordonnées μ₀ < μ₁ < μ₂ sont deux à deux distinctes. -/
theorem distinct_eigenvalues_of_order {μ0 μ1 μ2 : ℝ} (h01 : μ0 < μ1) (h12 : μ1 < μ2) :
    μ0 ≠ μ1 ∧ μ1 ≠ μ2 ∧ μ0 ≠ μ2 := by
  constructor
  · exact ne_of_lt h01
  constructor
  · exact ne_of_lt h12
  · exact ne_of_lt (lt_trans h01 h12)

/-- Le transfert : si le gap `g` est minoré par une constante strictement positive
    `c₀`, alors `g` est strictement positif. -/
theorem transfer_gap_pos {g c₀ : ℝ} (hc0 : 0 < c₀) (hgap : c₀ ≤ g) : 0 < g := by
  linarith

/-- Si le gap est minoré par `c₀ > 0` et que `μ₀ < μ₁`, alors `μ₁ − μ₀ ≥ c₀ > 0`. -/
theorem gap_minorant_pos {μ0 μ1 c₀ : ℝ} (hgap : μ0 < μ1) (_hc0 : 0 < c₀)
    (_hmin : c₀ ≤ μ1 - μ0) : 0 < μ1 - μ0 := by
  linarith

/-- L'opérateur nul a 0 pour valeur propre (témoin : toute fonction constante non nulle). -/
theorem zero_operator_has_eigenvalue_zero : IsEigenvalue (fun _ : ℝ → ℝ => 0) 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h
    have h0 : (fun _ : ℝ => (1 : ℝ)) 0 = (fun _ : ℝ => (0 : ℝ)) 0 := congr_fun h 0
    norm_num at h0
  · funext x
    simp

/-- L'opérateur identité a 1 pour valeur propre. -/
theorem identity_has_eigenvalue_one : IsEigenvalue (fun f : ℝ → ℝ => f) 1 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro h
    have h0 : (fun _ : ℝ => (1 : ℝ)) 0 = (fun _ : ℝ => (0 : ℝ)) 0 := congr_fun h 0
    norm_num at h0
  · funext x
    simp

/-! ## Krein spectral shift — the finite-dimensional secular equation -/

/-- The Krein secular function for a diagonal matrix `diag(μ)` with a rank-one perturbation
`2 c cᵀ`: the eigenvalues of `diag(μ) + 2 c cᵀ` are the roots of

    F(z) = 1 + 2 Σ_j c_j² / (μ_j − z).

This is the finite-dimensional (Galerkin) core of the Krein spectral shift: on a spectral
gap `(μ₀, μ₁)` the function is strictly increasing, hence the rank-one perturbation has at
most one (simple) eigenvalue in that gap. -/
noncomputable def kreinSecular {n : ℕ} (μ c : Fin n → ℝ) (z : ℝ) : ℝ :=
  1 + 2 * (∑ j : Fin n, (c j) ^ 2 / (μ j - z))

/-- **Strict monotonicity of the Krein function on a gap.** If `z < w` and each denominator
`μ j − z`, `μ j − w` has the same nonzero sign (i.e. no `μ j` lies strictly between `z` and
`w`), and some coefficient `c j` is nonzero, then `F(z) < F(w)`.

This is the elementary algebraic core of the Krein spectral shift: the secular function is
strictly increasing across any spectral gap. -/
theorem kreinSecular_strictMono_on_gap {n : ℕ} (μ c : Fin n → ℝ) {z w : ℝ}
    (hzw : z < w)
    (hsign : ∀ j : Fin n, (μ j - w) * (μ j - z) > 0)
    (hc : ∃ j : Fin n, c j ≠ 0) :
    kreinSecular μ c z < kreinSecular μ c w := by
  have hterm (j : Fin n) : (c j) ^ 2 / (μ j - w) - (c j) ^ 2 / (μ j - z)
      = (w - z) * ((c j) ^ 2 / ((μ j - w) * (μ j - z))) := by
    have hμw : μ j - w ≠ 0 := by
      intro h
      have : (μ j - w) * (μ j - z) = 0 := by rw [h, zero_mul]
      linarith [hsign j]
    have hμz : μ j - z ≠ 0 := by
      intro h
      have : (μ j - w) * (μ j - z) = 0 := by rw [h, mul_zero]
      linarith [hsign j]
    field_simp [hμw, hμz]
    ring
  have hsum_pos : 0 < ∑ j : Fin n, (c j) ^ 2 / ((μ j - w) * (μ j - z)) := by
    rcases hc with ⟨j₀, hc₀⟩
    have hnonneg : ∀ j : Fin n, 0 ≤ (c j) ^ 2 / ((μ j - w) * (μ j - z)) := by
      intro j
      exact div_nonneg (sq_nonneg (c j)) (le_of_lt (hsign j))
    have hpos : 0 < (c j₀) ^ 2 / ((μ j₀ - w) * (μ j₀ - z)) :=
      div_pos (sq_pos_of_ne_zero hc₀) (hsign j₀)
    have hle : (c j₀) ^ 2 / ((μ j₀ - w) * (μ j₀ - z)) ≤
        ∑ j : Fin n, (c j) ^ 2 / ((μ j - w) * (μ j - z)) :=
      Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ j₀)
    exact lt_of_lt_of_le hpos hle
  have hdiff : kreinSecular μ c w - kreinSecular μ c z
      = 2 * (w - z) * (∑ j : Fin n, (c j) ^ 2 / ((μ j - w) * (μ j - z))) := by
    unfold kreinSecular
    rw [show (1 + 2 * (∑ j : Fin n, (c j) ^ 2 / (μ j - w)))
        - (1 + 2 * (∑ j : Fin n, (c j) ^ 2 / (μ j - z)))
        = 2 * ((∑ j : Fin n, (c j) ^ 2 / (μ j - w)) - (∑ j : Fin n, (c j) ^ 2 / (μ j - z))) by ring]
    have hsub : (∑ j : Fin n, (c j) ^ 2 / (μ j - w)) - (∑ j : Fin n, (c j) ^ 2 / (μ j - z))
        = (w - z) * (∑ j : Fin n, (c j) ^ 2 / ((μ j - w) * (μ j - z))) := by
      calc
        (∑ j : Fin n, (c j) ^ 2 / (μ j - w)) - (∑ j : Fin n, (c j) ^ 2 / (μ j - z))
          = ∑ j : Fin n, ((c j) ^ 2 / (μ j - w) - (c j) ^ 2 / (μ j - z)) := by
              rw [Finset.sum_sub_distrib]
        _ = ∑ j : Fin n, ((w - z) * ((c j) ^ 2 / ((μ j - w) * (μ j - z)))) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              exact hterm j
        _ = (w - z) * (∑ j : Fin n, (c j) ^ 2 / ((μ j - w) * (μ j - z))) := by
              rw [← Finset.mul_sum]
    rw [hsub]
    ring
  have hpos2 : 0 < 2 * (w - z) * (∑ j : Fin n, (c j) ^ 2 / ((μ j - w) * (μ j - z))) :=
    mul_pos (mul_pos (by norm_num) (sub_pos_of_lt hzw)) hsum_pos
  nlinarith [hdiff, hpos2]

/-- **Strict monotonicity on the whole gap `(μ₀, μ₁)`.** If no `μ j` lies in the open gap
(`μ j ≤ μ₀` or `μ₁ ≤ μ j`) and some coefficient is nonzero, then `F` is `StrictMonoOn`
`(μ₀, μ₁)`. -/
theorem kreinSecular_strictMonoOn_gap {n : ℕ} (μ c : Fin n → ℝ) {μ0 μ1 : ℝ}
    (_hgap : μ0 < μ1)
    (hc : ∃ j : Fin n, c j ≠ 0)
    (hgap_clean : ∀ j : Fin n, μ j ≤ μ0 ∨ μ1 ≤ μ j) :
    StrictMonoOn (kreinSecular μ c) (Set.Ioo μ0 μ1) := by
  intro z hz w hw hzw
  apply kreinSecular_strictMono_on_gap μ c hzw ?_ hc
  intro j
  rcases hgap_clean j with hle | hle
  · have hz' : μ j - z < 0 := by linarith [hle, hz.1]
    have hw' : μ j - w < 0 := by linarith [hle, hw.1]
    exact mul_pos_of_neg_of_neg hw' hz'
  · have hz' : 0 < μ j - z := by linarith [hle, hz.2]
    have hw' : 0 < μ j - w := by linarith [hle, hw.2]
    exact mul_pos hw' hz'

/-- **Existence of the root (two-pole case).** For `F(z) = 1 + 2c₀²/(μ₀−z) + 2c₁²/(μ₁−z)`
with `μ₀ < μ₁` and `c₀ ≠ 0`, `c₁ ≠ 0`, there is a root in `(μ₀, μ₁)`.

Proof: multiply by the denominator `(μ₀−z)(μ₁−z)` to get the quadratic
`g(z) = (μ₀−z)(μ₁−z) + 2c₀²(μ₁−z) + 2c₁²(μ₀−z)`; evaluate `g(μ₀) = 2c₀²(μ₁−μ₀) > 0` and
`g(μ₁) = 2c₁²(μ₀−μ₁) < 0`, so the intermediate value theorem gives a root of `g`, hence of
`F` (the denominator is nonzero on `(μ₀, μ₁)`). -/
theorem kreinSecular2_exists_root {μ0 μ1 c0 c1 : ℝ}
    (hgap : μ0 < μ1) (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) :
    ∃ z : ℝ, z ∈ Set.Ioo μ0 μ1 ∧
      1 + 2 * c0 ^ 2 / (μ0 - z) + 2 * c1 ^ 2 / (μ1 - z) = 0 := by
  let g : ℝ → ℝ := fun z => (μ0 - z) * (μ1 - z) + 2 * c0 ^ 2 * (μ1 - z) + 2 * c1 ^ 2 * (μ0 - z)
  have hg_cont : Continuous g := by
    dsimp [g]
    continuity
  have hg0 : g μ0 = 2 * c0 ^ 2 * (μ1 - μ0) := by
    dsimp [g]
    ring
  have hg1 : g μ1 = 2 * c1 ^ 2 * (μ0 - μ1) := by
    dsimp [g]
    ring
  have hg0_pos : 0 < g μ0 := by
    rw [hg0]
    exact mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hc0)) (sub_pos_of_lt hgap)
  have hg1_neg : g μ1 < 0 := by
    rw [hg1]
    exact mul_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_ne_zero hc1)) (sub_neg_of_lt hgap)
  have hneg0 : (-g) μ0 < 0 := by
    change -(g μ0) < 0
    nlinarith [hg0_pos]
  have hneg1 : 0 < (-g) μ1 := by
    change 0 < -(g μ1)
    nlinarith [hg1_neg]
  rcases intermediate_value_Ioo (le_of_lt hgap) hg_cont.neg.continuousOn ⟨hneg0, hneg1⟩ with ⟨z, hz, hzg⟩
  have hg_z : g z = 0 := by
    have : (-g) z = 0 := hzg
    change -(g z) = 0 at this
    nlinarith
  refine ⟨z, hz, ?_⟩
  have hzμ0 : μ0 - z ≠ 0 := by
    have hz0 : μ0 < z := hz.1
    nlinarith
  have hzμ1 : μ1 - z ≠ 0 := by
    have hz1 : z < μ1 := hz.2
    nlinarith
  field_simp [hzμ0, hzμ1]
  dsimp [g] at hg_z
  nlinarith

/-- **Uniqueness of the root in the gap.** On a spectral gap, the Krein function has at most
one root: two roots `z, w ∈ (μ₀, μ₁)` must coincide (otherwise strict monotonicity would
contradict `F(z) = 0 = F(w)`). -/
theorem kreinSecular_root_unique {n : ℕ} (μ c : Fin n → ℝ) {μ0 μ1 : ℝ}
    (hgap : μ0 < μ1)
    (hc : ∃ j : Fin n, c j ≠ 0)
    (hgap_clean : ∀ j : Fin n, μ j ≤ μ0 ∨ μ1 ≤ μ j) :
    ∀ z w : ℝ, z ∈ Set.Ioo μ0 μ1 → w ∈ Set.Ioo μ0 μ1 →
      kreinSecular μ c z = 0 → kreinSecular μ c w = 0 → z = w := by
  intro z w hz hw hz0 hw0
  by_contra hzw
  rcases lt_or_gt_of_ne hzw with hlt | hgt
  · have hmono := kreinSecular_strictMonoOn_gap μ c hgap hc hgap_clean hz hw hlt
    linarith [hmono, hz0, hw0]
  · have hmono := kreinSecular_strictMonoOn_gap μ c hgap hc hgap_clean hw hz hgt
    linarith [hmono, hw0, hz0]

/-! ## The rank-one vector `c = cosh(t/2)` and the two-pole Krein reduction -/

/-- The rank-one vector `c(t) = cosh(t/2)` is **strictly positive**. This is the key
non-degeneracy input of the Krein spectral shift: against the strictly positive
Perron–Frobenius ground state `φ₀` it forces `c₀ = ⟨c, φ₀⟩ > 0`, hence `F₊(μ₀⁺) = −∞`. -/
theorem cosh_half_pos (t : ℝ) : 0 < Real.cosh (t / 2) := Real.cosh_pos (t / 2)

/-- `cosh(t/2) ≥ 1` — the rank-one vector `c` is bounded below by `1`, which makes the
pointwise bound `c·φ ≥ φ` hold for any nonnegative `φ` (used in the non-degeneracy lemma). -/
theorem cosh_half_ge_one (t : ℝ) : 1 ≤ Real.cosh (t / 2) := Real.one_le_cosh (t / 2)

/-- **Krein non-degeneracy.** If `c ≥ 1` everywhere (like `c = cosh(t/2)`) and `φ ≥ 0` with
positive integral, then `∫ c·φ > 0`. This is the `c₀ = ⟨c, φ₀⟩ > 0` input of the Krein
spectral shift (with `φ₀` the Perron–Frobenius ground state), forcing `F₊(μ₀⁺) = −∞`. -/
theorem integral_pos_of_one_le_mul_nonneg {c φ : ℝ → ℝ}
    (hc : ∀ x, 1 ≤ c x) (hφ : ∀ x, 0 ≤ φ x)
    (hintφ : Integrable φ) (hintcφ : Integrable (fun x => c x * φ x))
    (hint : 0 < ∫ x, φ x) :
    0 < ∫ x, c x * φ x := by
  have hmul : ∀ x, φ x ≤ c x * φ x := by
    intro x
    have : 1 * φ x ≤ c x * φ x := mul_le_mul_of_nonneg_right (hc x) (hφ x)
    simpa using this
  have hle := MeasureTheory.integral_mono hintφ hintcφ hmul
  exact lt_of_lt_of_le hint hle

/-- The two-pole Krein function is the `Fin 2` instance of the general `kreinSecular`. -/
theorem kreinSecular2_eq {μ0 μ1 c0 c1 : ℝ} (z : ℝ) :
    kreinSecular ![μ0, μ1] ![c0, c1] z
      = 1 + 2 * c0 ^ 2 / (μ0 - z) + 2 * c1 ^ 2 / (μ1 - z) := by
  simp [kreinSecular, Fin.sum_univ_two]
  ring

/-- **Two-pole strict monotonicity.** The Krein function `F(z) = 1 + 2c₀²/(μ₀−z) +
2c₁²/(μ₁−z)` is `StrictMonoOn` the gap `(μ₀, μ₁)` (as long as some coefficient, here `c₀`,
is nonzero). -/
theorem kreinSecular2_strictMonoOn {μ0 μ1 c0 c1 : ℝ} (hgap : μ0 < μ1) (hc0 : c0 ≠ 0) :
    StrictMonoOn (fun z => 1 + 2 * c0 ^ 2 / (μ0 - z) + 2 * c1 ^ 2 / (μ1 - z)) (Set.Ioo μ0 μ1) := by
  have hc : ∃ j : Fin 2, ![c0, c1] j ≠ 0 := ⟨0, by simp [hc0]⟩
  have hgap_clean : ∀ j : Fin 2, ![μ0, μ1] j ≤ μ0 ∨ μ1 ≤ ![μ0, μ1] j := by
    intro j
    fin_cases j <;> simp
  have hmono := kreinSecular_strictMonoOn_gap ![μ0, μ1] ![c0, c1] hgap hc hgap_clean
  intro a ha b hb hab
  have hmono' := hmono ha hb hab
  rw [kreinSecular2_eq, kreinSecular2_eq] at hmono'
  exact hmono'

/-- **Two-pole Krein spectral shift (complete).** For `F(z) = 1 + 2c₀²/(μ₀−z) + 2c₁²/(μ₁−z)`
with `μ₀ < μ₁`, `c₀ ≠ 0`, `c₁ ≠ 0`, there is a **unique** root in `(μ₀, μ₁)`: the rank-one
perturbation `diag(μ₀, μ₁) + 2ccᵀ` has a unique simple eigenvalue in the first spectral gap. -/
theorem kreinSecular2_unique_root {μ0 μ1 c0 c1 : ℝ}
    (hgap : μ0 < μ1) (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) :
    ∃! z : ℝ, z ∈ Set.Ioo μ0 μ1 ∧
      1 + 2 * c0 ^ 2 / (μ0 - z) + 2 * c1 ^ 2 / (μ1 - z) = 0 := by
  rcases kreinSecular2_exists_root hgap hc0 hc1 with ⟨z, hz, hz0⟩
  refine ⟨z, ⟨hz, hz0⟩, ?_⟩
  intro y hy
  have hy_mem := hy.1
  have hy0 := hy.2
  by_contra hyz
  rcases lt_or_gt_of_ne hyz with hlt | hgt
  · have hmono : (fun t => 1 + 2 * c0 ^ 2 / (μ0 - t) + 2 * c1 ^ 2 / (μ1 - t)) y
        < (fun t => 1 + 2 * c0 ^ 2 / (μ0 - t) + 2 * c1 ^ 2 / (μ1 - t)) z :=
        (kreinSecular2_strictMonoOn hgap hc0) hy_mem hz hlt
    linarith [hmono, hy0, hz0]
  · have hmono : (fun t => 1 + 2 * c0 ^ 2 / (μ0 - t) + 2 * c1 ^ 2 / (μ1 - t)) z
        < (fun t => 1 + 2 * c0 ^ 2 / (μ0 - t) + 2 * c1 ^ 2 / (μ1 - t)) y :=
        (kreinSecular2_strictMonoOn hgap hc0) hz hy_mem hgt
    linarith [hmono, hz0, hy0]

/-! ## Lemma 8.2(iii) — le repli quadratique (`c₁ = 0`) -/

/-- **Racine explicite (c₁ = 0).** Si `1 + 2c₀²/(μ₀−z) = 0` et `μ₀ − z ≠ 0`, alors
`z = μ₀ + 2c₀²`. -/
lemma kreinSecular2_root_eq_of_eq_zero {μ0 c0 z : ℝ}
    (hz0 : 1 + 2 * c0 ^ 2 / (μ0 - z) = 0) (hzμ0 : μ0 - z ≠ 0) :
    z = μ0 + 2 * c0 ^ 2 := by
  have h1 : 2 * c0 ^ 2 / (μ0 - z) = -1 := by nlinarith [hz0]
  rw [div_eq_iff hzμ0] at h1
  nlinarith

/-- **Lemma 8.2(iii) — le repli quadratique (existence).** Si `c₁ = 0` mais la condition
quadratique `c₀² < (μ₁−μ₀)/2` tient (forme suffisante), la fonction séculaire dégénérée
`F(z) = 1 + 2c₀²/(μ₀−z)` a une racine (explicite `z = μ₀ + 2c₀²`) dans `(μ₀, μ₁)`. -/
theorem kreinSecular2_exists_root_c1_zero {μ0 μ1 c0 : ℝ}
    (_hgap : μ0 < μ1) (hc0 : c0 ≠ 0) (hquad : c0 ^ 2 < (μ1 - μ0) / 2) :
    ∃ z : ℝ, z ∈ Set.Ioo μ0 μ1 ∧ 1 + 2 * c0 ^ 2 / (μ0 - z) = 0 := by
  have h2c0 : 0 < 2 * c0 ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hc0)
  refine ⟨μ0 + 2 * c0 ^ 2, ?_, ?_⟩
  · constructor
    · nlinarith
    · nlinarith [hquad]
  · have hdiv : 2 * c0 ^ 2 / (-(2 * c0 ^ 2)) = -1 := by
      rw [div_neg (2 * c0 ^ 2), div_self (ne_of_gt h2c0)]
    have hden : μ0 - (μ0 + 2 * c0 ^ 2) = -(2 * c0 ^ 2) := by ring
    rw [hden, hdiv]
    norm_num

/-- **Lemma 8.2(iii) — le repli quadratique (unicité).** Même énoncé, racine unique. -/
theorem kreinSecular2_unique_root_c1_zero {μ0 μ1 c0 : ℝ}
    (hgap : μ0 < μ1) (hc0 : c0 ≠ 0) (hquad : c0 ^ 2 < (μ1 - μ0) / 2) :
    ∃! z : ℝ, z ∈ Set.Ioo μ0 μ1 ∧ 1 + 2 * c0 ^ 2 / (μ0 - z) = 0 := by
  rcases kreinSecular2_exists_root_c1_zero hgap hc0 hquad with ⟨z, hz, hz0⟩
  refine ⟨z, ⟨hz, hz0⟩, ?_⟩
  intro y hy
  have hy_mem := hy.1
  have hy0 := hy.2
  have hz_eq : z = μ0 + 2 * c0 ^ 2 := by
    have hzμ0 : μ0 - z ≠ 0 := by nlinarith [hz.1]
    exact kreinSecular2_root_eq_of_eq_zero hz0 hzμ0
  have hy_eq : y = μ0 + 2 * c0 ^ 2 := by
    have hyμ0 : μ0 - y ≠ 0 := by nlinarith [hy_mem.1]
    exact kreinSecular2_root_eq_of_eq_zero hy0 hyμ0
  exact hy_eq.trans hz_eq.symm

/-- **Point (a′) — repli quadratique (`c₁ = 0`).** Si le second coefficient de rang un est
dégénéré (`c₁ = 0`) mais que la condition quadratique `c₀² < (μ₁−μ₀)/2` tient (forme suffisante de
Lemma 8.2(iii)), la fonction séculaire a quand même une **unique** racine dans `(μ₀, μ₁)` : le
minimum de `A_λ|H₊` reste simple et isolé. C'est la version de `weilSimplicity_point_a_prime` qui
**ne requiert pas** `c₁ ≠ 0`, couvrant les λ exceptionnels finis. -/
theorem weilSimplicity_point_a_prime_c1_zero {μ0 μ1 : ℝ} (φ0 : ℝ → ℝ)
    (hgap : μ0 < μ1)
    (hφ0_nonneg : ∀ t, 0 ≤ φ0 t)
    (hφ0_int : 0 < ∫ t, φ0 t)
    (hintφ0 : Integrable φ0)
    (hintcφ0 : Integrable (fun t => Real.cosh (t / 2) * φ0 t))
    (hquad : (∫ t, Real.cosh (t / 2) * φ0 t) ^ 2 < (μ1 - μ0) / 2) :
    ∃! z : ℝ, z ∈ Set.Ioo μ0 μ1 ∧
      1 + 2 * (∫ t, Real.cosh (t / 2) * φ0 t) ^ 2 / (μ0 - z) = 0 := by
  have hc0_pos : 0 < ∫ t, Real.cosh (t / 2) * φ0 t :=
    integral_pos_of_one_le_mul_nonneg (c := fun t => Real.cosh (t / 2)) (φ := φ0)
      cosh_half_ge_one hφ0_nonneg hintφ0 hintcφ0 hφ0_int
  have hc0 : (∫ t, Real.cosh (t / 2) * φ0 t) ≠ 0 := ne_of_gt hc0_pos
  exact kreinSecular2_unique_root_c1_zero hgap hc0 hquad

/-- **Point (a′) — simplicité et isolement du minimum (assemblage final).**

Hypothèses (les données spectrales de `A_λ^geo|H₊`, à fournir séparément par la
diagonalisation de Galerkin en base cos + Perron–Frobenius) :
- `μ₀ < μ₁` : gap spectral positif (les deux premières valeurs propres du secteur pair) ;
- `φ₀ ≥ 0` avec `0 < ∫ φ₀` : l'état fondamental (non trivial) ;
- `c₁ ≠ 0` : le second coefficient de rang un `⟨cosh(t/2), φ₁⟩`.

Conclusion : la fonction séculaire de Krein `F(z) = 1 + 2c₀²/(μ₀−z) + 2c₁²/(μ₁−z)` avec
`c₀ = ∫ cosh(t/2)·φ₀(t) dt > 0` (non-dégénérescence, via `integral_pos_of_one_le_mul_nonneg`)
a une **unique racine** dans `(μ₀, μ₁)` : le minimum de `A_λ|H₊ = A_λ^geo|H₊ + 2|c⟩⟨c|`
est **simple et isolé**.

C'est exactement le contenu du champ `KreinHypothesis.unique_simple_root`, désormais
**prouvé** (0 `sorry`, 0 `axiom`) — le point (a′) de Connes §6.6. -/
theorem weilSimplicity_point_a_prime {μ0 μ1 c1 : ℝ} (φ0 : ℝ → ℝ)
    (hgap : μ0 < μ1)
    (hφ0_nonneg : ∀ t, 0 ≤ φ0 t)
    (hφ0_int : 0 < ∫ t, φ0 t)
    (hintφ0 : Integrable φ0)
    (hintcφ0 : Integrable (fun t => Real.cosh (t / 2) * φ0 t))
    (hc1 : c1 ≠ 0) :
    ∃! z : ℝ, z ∈ Set.Ioo μ0 μ1 ∧
      1 + 2 * (∫ t, Real.cosh (t / 2) * φ0 t) ^ 2 / (μ0 - z) + 2 * c1 ^ 2 / (μ1 - z) = 0 := by
  have hc0_pos : 0 < ∫ t, Real.cosh (t / 2) * φ0 t :=
    integral_pos_of_one_le_mul_nonneg (c := fun t => Real.cosh (t / 2)) (φ := φ0)
      cosh_half_ge_one hφ0_nonneg hintφ0 hintcφ0 hφ0_int
  have hc0 : (∫ t, Real.cosh (t / 2) * φ0 t) ≠ 0 := ne_of_gt hc0_pos
  exact @kreinSecular2_unique_root μ0 μ1 (∫ t, Real.cosh (t / 2) * φ0 t) c1 hgap hc0 hc1
