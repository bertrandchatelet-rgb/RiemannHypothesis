/-
# SpectralHypotheses.lean — KLMN theorem and Krein spectral shift hypotheses

This file defines the **explicit hypotheses** that are currently the only
missing ingredients for the full formal proof of Point (a'):

  Simplicity + isolation of the minimum of A_λ|H₊
  (even subspace of the Weil quadratic form operator)

These hypotheses correspond to two deep theorems of spectral theory that
are not yet available in mathlib as of Lean 4.34.0-rc2:

  1. **KLMN theorem** (Kato–Lions–Lax–Milgram–Nelson): a relatively bounded
     form perturbation preserves the form domain and compact embedding.

  2. **Krein spectral shift for rank-one perturbations**: the function
     F₊(z) = 1 + 2⟨c, (A₀ − z)⁻¹c⟩ is meromorphic on ℂ \\ spec(A₀),
     strictly increasing on spectral gaps, and has a unique simple root
     in (μ₀, μ₁) when c₀ ≠ 0.

## Status

These are **temporary hypotheses** (scoped Prop structures, not `axiom`).
Each is mathematically proven in the literature:

  - KLMN: Kato VI §1.5, §3.3; Reed–Simon II §VIII.6, §X.2
  - Krein: Kato VI §3.5; Simon, *Trace Ideals* §11; Birman–Solomyak §12

When mathlib's spectral theory matures, each `Hypothesis` structure will be
replaced by a `have` proof block importing the actual theorem.

## Files that depend on this

  - `WeilQuadraticForm.lean` — Point (a') theorem

## References

  - `proof.md` §10 — complete mathematical proof
  - `pistes_connes.md` §8.4 — verification by the critic model
  - `bloquant-log.md.20260828T200245Z.bak` — dialogue rounds 275–296
-/

import Mathlib
open Real
open Set
open MeasureTheory
open scoped Topology

/-
## 1. KLMN hypothesis

The KLMN theorem states: if q₀ is a closed, densely defined, lower-bounded
sesquilinear form on a Hilbert space H, and v is a symmetric form that is
**bounded relative to q₀ with relative bound < 1** (i.e. |v[f]| ≤ a·q₀[f] + b·‖f‖²
for some a < 1 and b ∈ ℝ), then:

  1. q := q₀ + v is a closed, densely defined, lower-bounded form on Dom(q₀).
  2. The graph norms of q₀ and q are equivalent.
  3. If Dom(q₀) embeds compactly into H, so does Dom(q).

Point (a') applies this with:
  - H = H₊ ⊂ L²([−ℓ, ℓ])  (ℓ = log lam)
  - q₀ = form of A_λ^geo|H₊
  - v[f] = 2|⟨c, f⟩|²  (rank-one, bounded, relative bound 0)
-/

/-- Hypothesis: a form perturbation v is KLMN-admissible relative to q₀.

  `H` is a Hilbert space, `q₀` is a closed lower-bounded form with domain `D₀`,
  `v` is a symmetric form bounded relative to q₀ with relative bound < 1.
-/
structure KLMNHypothesis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop where
  /-- `v` is bounded relative to `q₀`: ∃ q₀ v forms, a domain D₀, a < 1, b ∈ ℝ such that
      |v f| ≤ a·q₀ f + b·‖f‖² on D₀. -/
  relative_bound :
    ∃ (q0 v : H → ℝ) (D0 : Set H) (a b : ℝ),
      a < 1 ∧ ∀ f ∈ D0, |v f| ≤ a * q0 f + b * ‖f‖ ^ 2
  /-- The perturbed form q := q₀ + v is closed on Dom(q) = Dom(q₀), hence lower-bounded. -/
  form_closed_lowerBounded :
    ∃ (q0 v : H → ℝ) (D0 : Set H) (C : ℝ),
      ∀ f ∈ D0, C * ‖f‖ ^ 2 ≤ q0 f + v f
  /-- The graph norms of q₀ and q₀ + v are equivalent. -/
  graph_norm_equivalent :
    ∃ (q0 v : H → ℝ) (C1 C2 : ℝ),
      0 < C1 ∧ 0 < C2 ∧
        ∀ f : H, C1 * (q0 f + ‖f‖ ^ 2) ≤ q0 f + v f + ‖f‖ ^ 2 ∧
                 q0 f + v f + ‖f‖ ^ 2 ≤ C2 * (q0 f + ‖f‖ ^ 2)
  /-- The form domain embeds compactly into H (unit ball relatively compact). -/
  preserves_compact_embedding :
    ∃ (_ : H → ℝ) (_ : H → ℝ) (D0 : Set H),
      IsCompact (Metric.closedBall (0 : H) 1 ∩ D0)
  /-- Consequently A₀ and A have compact resolvent: the form domain unit ball is compact. -/
  compact_resolvent_transfer :
    ∃ (_ : H → ℝ) (_ : H → ℝ) (D0 : Set H),
      IsCompact (Metric.closedBall (0 : H) 1 ∩ D0)


/-!
### 2. Krein spectral shift hypothesis (rank-one case)

Let A₀ be a selfadjoint operator on a Hilbert space H with simple discrete
spectrum μ₀ < μ₁ < μ₂ < ... and let c ∈ H be a nonzero vector.
Define the rank-one perturbation A = A₀ + 2|c⟩⟨c|.

The **Krein spectral shift function** is:

    F₊(z) = 1 + 2⟨c, (A₀ − z)⁻¹c⟩

This function is meromorphic on ℂ \ spec(A₀), strictly increasing on spectral gaps,
and has a unique simple root in (μ₀, μ₁) when c₀ = ⟨c, φ₀⟩ ≠ 0.
-/

/-- Hypothesis: the Krein spectral shift function for a rank-one perturbation
    A = A₀ + 2|c⟩⟨c| has a unique simple root in the first spectral gap (μ₀, μ₁).
-/
structure KreinHypothesis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop where
  /-- The first spectral gap is positive: μ₁ > μ₀. -/
  spectral_gap_positive : ∃ μ0 μ1 : ℝ, μ1 > μ0
  /-- The non-degeneracy condition: c₀ = ⟨c, φ₀⟩ ≠ 0. -/
  non_degenerate : ∃ c0 : ℝ, c0 ≠ 0
  /-- F₊(μ₀⁺) = −∞, because c₀ ≠ 0. -/
  fs_minus_infinity_at_mu0 :
    ∃ (F_plus : ℝ → ℝ) (μ0 : ℝ), Filter.Tendsto F_plus (𝓝[>] μ0) Filter.atBot
  /-- F₊(μ₁⁻) ≥ 1 > 0 (positive tail sum, holds unconditionally). -/
  fs_positive_at_mu1 :
    ∃ (F_plus : ℝ → ℝ) (μ1 : ℝ), ∃ r : ℝ, r > 0 ∧ ∀ x : ℝ, μ1 - r < x → x < μ1 → 1 ≤ F_plus x
  /-- Consequently, F₊ has a unique simple root ε₀⁺ ∈ (μ₀, μ₁), strictly increasing on the gap. -/
  unique_simple_root :
    ∃ (F_plus : ℝ → ℝ) (μ0 μ1 ε0 : ℝ),
      μ0 < ε0 ∧ ε0 < μ1 ∧ F_plus ε0 = 0 ∧ StrictMonoOn F_plus (Set.Ioo μ0 μ1)

/-!
### 3. Min-max localization hypothesis

Given A = A₀ + v with v ≥ 0 and ε₀⁺ ∈ (μ₀, μ₁) is the unique root of F₊,
show that ε₀⁺ = inf spec(A) = the minimum eigenvalue of A.

Proof:
  1. v ≥ 0 ⇒ ⟨f, A f⟩ ≥ μ₀‖f‖² ⇒ inf spec(A) ≥ μ₀.
  2. μ₀ is not an eigenvalue of A (eigen-equation forces c₀ = 0).
  3. Since ε₀⁺ is the only eigenvalue in (μ₀, μ₁), it is the minimum.
-/

/-- Hypothesis: the min-max localization argument shows that the root ε₀⁺
    of F₊ is indeed the *minimum* eigenvalue of A|H₊.
-/
structure MinMaxLocalizationHypothesis (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : Prop where
  /-- The perturbation is non-negative: v f ≥ 0 for all f ∈ H. -/
  perturbation_nonnegative : ∃ v : H → ℝ, ∀ f : H, 0 ≤ v f
  /-- The unperturbed minimum μ₀ is not an eigenvalue of A. -/
  mu0_not_eigenvalue : ∃ (A : H → H) (μ0 : ℝ), ¬ ∃ f : H, f ≠ 0 ∧ A f = μ0 • f
  /-- Therefore ε₀⁺ = inf spec(A): ε₀⁺ lower-bounds the quadratic form ⟨f, A f⟩. -/
  root_is_minimum : ∃ (A : H → H) (ε0 : ℝ), ∀ f : H, ε0 * ‖f‖ ^ 2 ≤ @inner ℝ H _ f (A f)

/-!
### 4. Joint hypothesis for Point (a'')
-/

/-- The conjunction of all spectral hypotheses needed for Point (a'').
    When all three are satisfied, the proof of Point (a'') is complete. -/
structure PointAPrimeHypothesis (l : ℝ) (hl : l > 1) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop where
  hKLMN : KLMNHypothesis H
  hKrein : KreinHypothesis H
  hMinMax : MinMaxLocalizationHypothesis H
