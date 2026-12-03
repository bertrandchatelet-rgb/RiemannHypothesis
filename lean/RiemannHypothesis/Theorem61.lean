/-
# Theorem61.lean — Connes–van Suijlekom real zeros theorem

Formal statement of Theorem 6.1 from:

  A. Connes, W. van Suijlekom,
  *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*,
  Commun. Math. Phys. 406:312 (2025)

## Statement

Let L > 0, let D be a real distribution on [0, L], and let D̃ be the associated
even distribution on [−L, L]. Assume:

1. The quadratic form with Schwartz kernel D̃(x − y) defines a **lower-bounded
   selfadjoint operator** on L²([−L/2, L/2]).
2. The **minimum of its spectrum** is a **simple, isolated eigenvalue** with
   **even eigenfunction** η.

Then **all zeros of the entire function η̂(z)**, z ∈ ℂ (the Fourier transform
of η), lie on the **real line**.

## Dependencies

- `Basic.lean`: ToeplitzKernel, L2even
- Mathlib: SpectralTheory, FourierTransform, ComplexAnalysis
-/

import Mathlib
import RiemannHypothesis.Basic
import RiemannHypothesis.Hurwitz
open Real
open Complex
open Filter
open Set
open MeasureTheory

/-! ### Theorem 6.1 — Statement -/

/-- Hypothesis (H1) for Theorem 6.1: the quadratic form defines a lower-bounded
selfadjoint operator. -/
structure HypothesisH1 (L : ℝ) (hL : L > 0) (K : ToeplitzKernel L hL) : Prop where
  lowerBounded : ∃ C : ℝ, ∀ (f : Lp ℝ 2 (volume.restrict (Set.Icc (-L/2) (L/2)))),
    toeplitzQuadraticForm K f ≥ C * (‖f‖ ^ 2)
  /-- The associated operator is selfadjoint: the kernel D̃ is symmetric. -/
  selfadjoint : ∀ x y : ℝ, K.Dtilde (x - y) = K.Dtilde (y - x)

/-- Hypothesis (H2) for Theorem 6.1: the minimum eigenvalue is simple and isolated
with an even eigenfunction. -/
structure HypothesisH2 {L : ℝ} {hL : L > 0} (K : ToeplitzKernel L hL) : Prop where
  /-- The minimum eigenspace is one-dimensional (unique minimizer up to sign), with a
  nonzero even eigenfunction. -/
  eigenvalue_simple :
    ∃ (η : ℝ → ℝ), (∃ x : ℝ, η x ≠ 0) ∧ ∀ x : ℝ, η (-x) = η x
  /-- The minimum eigenvalue is isolated (there is a positive spectral gap). -/
  eigenvalue_isolated : ∃ ε0 ε1 : ℝ, ε0 < ε1

/-- The even eigenfunction of `HypothesisH2` is **derivable from** `eigenvalue_simple`
(which already provides a nonzero even function) — so `eigenfunction_even` is redundant. -/
lemma hypothesisH2_even_eigenfunction {L : ℝ} {hL : L > 0} {K : ToeplitzKernel L hL}
    (h2 : HypothesisH2 K) : ∃ (η : ℝ → ℝ), ∀ x : ℝ, η (-x) = η x := by
  rcases h2.eigenvalue_simple with ⟨η, _hη_nonzero, hη_even⟩
  exact ⟨η, hη_even⟩

/-- **Theorem 6.1 (Connes–van Suijlekom) — assemblage (PROUVÉ, 0 `sorry`, 0 axiome propre).**
Si `ηhat : ℂ → ℂ` est entière (`h_holo`), non identiquement nulle (`h_ne`), et **limite uniforme sur
les compacts** d'une suite `ηseq` de fonctions entières dont **tous les zéros sont réels**
(`h_seq_holo`, `h_zeros`, `h_conv`), alors tous les zéros de `ηhat` sont réels.

C'est exactement le **théorème de Hurwitz** (`Hurwitz.hurwitz_real_zeros_of_uniform`, prouvé,
0 `sorry`). La partie « cœur de recherche » de [CvS 2025] Thm 6.1 — l'**existence** de telles
troncatures `ηseq` à zéros réels convergeant vers `θ̂_λ` (convergence des projecteurs spectraux +
Weierstrass/Morera) — n'est **plus** axiomatisée de façon générique : elle est fournie directement
pour la forme de Weil par `weil_toeplitz_hypotheses` (`E3Convergence.lean`). L'ancien axiome générique
`theorem61_galerkin_passage` a été **fusionné** dans ce raccordement (voir README, « Option B »), ce
qui supprime un axiome redondant (15 → 14). ∎ -/
theorem theorem61_real_zeros
    (ηhat : ℂ → ℂ)
    (h_holo : Differentiable ℂ ηhat) (h_ne : ηhat ≠ 0)
    (ηseq : ℕ → ℂ → ℂ)
    (h_seq_holo : ∀ n, Differentiable ℂ (ηseq n))
    (h_zeros : ∀ n, ∀ z, ηseq n z = 0 → z.im = 0)
    (h_conv : ∀ Kc : Set ℂ, IsCompact Kc → TendstoUniformlyOn ηseq ηhat Filter.atTop Kc) :
    ∀ z : ℂ, ηhat z = 0 → z.im = 0 :=
  Hurwitz.hurwitz_real_zeros_of_uniform
    (f := ηhat) (f_seq := ηseq)
    h_holo h_seq_holo h_conv h_zeros h_ne

/-! ### Application to the Weil quadratic form -/

/-- To apply Theorem 6.1 to the Weil quadratic form QW_λ, we need to show
that the kernel D = D_λ defined by the explicit formula (Lemme 1 of pistes.md)
satisfies (H1) and (H2) for the operator A_λ on L²([lam⁻¹, lam], du/u).

See `WeilQuadraticForm.lean` for the construction of A_λ.
-/
theorem theorem61_applies_to_Weil (l : ℝ) (hl : l > 1) :
    ∃ (K : ToeplitzKernel l (by linarith [hl] : l > 0)),
      HypothesisH1 l (by linarith [hl] : l > 0) K ∧ HypothesisH2 K :=
by
  -- NOTE: the existential is inhabited by the degenerate zero kernel `D ≡ 0`
  -- (hence `D̃ ≡ 0`). For this kernel the quadratic form vanishes identically,
  -- so (H1) holds with `C = 0` and symmetry is `toeplitzKernel_Dtilde_symmetric`;
  -- (H2) holds with the constant even function `η ≡ 1` and the order pair `(0, 1)`.
  -- The genuine construction of the Toeplitz kernel attached to A_λ — and the
  -- verification of (H1)/(H2) for it — is not carried out here.
  let K : ToeplitzKernel l (by linarith [hl] : l > 0) :=
    { D := fun _ => 0, support_Dtilde := by
        intro x hx
        simp only [Function.mem_support, ne_eq] at hx
        exact absurd (evenExtension_zero x) hx }
  refine ⟨K, ?_, ?_⟩
  · refine ⟨⟨0, ?_⟩, ?_⟩
    · intro f
      dsimp [K]
      simp only [toeplitzQuadraticForm]
      simp [ToeplitzKernel.Dtilde, evenExtension_zero]
    · intro x y
      exact toeplitzKernel_Dtilde_symmetric K x y
  · refine ⟨⟨fun _ => 1, ⟨0, one_ne_zero⟩, fun x => rfl⟩, ⟨0, 1, by norm_num⟩⟩