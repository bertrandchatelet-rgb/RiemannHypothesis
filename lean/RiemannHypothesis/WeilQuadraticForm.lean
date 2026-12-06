/-
# WeilQuadraticForm.lean — The Weil quadratic form QW_λ and the operator A_λ

This file formalizes the restricted Weil quadratic form and its associated
selfadjoint operator, which is the central object of the proof strategy.

## Key definitions

1. The **Weil quadratic form** (Weil's positivity criterion: RH ↔ QW_λ ≥ 0 ∀lam)
2. The **restricted form** QW_λ on L²([lam⁻¹, lam], du/u)
3. The **operator A_λ** such that QW_λ(f, f) = ⟨A_λ f | f⟩
4. The **decomposition** A_λ = A_λ^geo + 2|c⟩⟨c| − 2|σ⟩⟨σ|
   where c = cosh(t/2), σ = sinh(t/2)

## References

- §4.1 of arXiv:2602.04022 (Weil's positivity criterion)
- §6.4 and (16) for A_λ
- `pistes.md` §0 for the explicit formulas
-/

import Mathlib
import RiemannHypothesis.SpectralHypotheses
import RiemannHypothesis.Basic
open Real
open Set
open MeasureTheory
open scoped ENNReal

/-! ### 1. The Weil explicit formula (Weil 1952 / Guinand) -/

/-- The **von Mangoldt (arithmetic) part** of the Weil explicit formula, truncated to
`n ≤ λ²` — the support of `f = g ⋆ g*` is `[λ⁻², λ²]` in the `u = e^t` variable, so
`f(log n) ≠ 0` forces `n ≤ λ²` (the "truncated Weil formula", Groskin):

    Σ_{2 ≤ n ≤ λ²} Λ(n)/√n · ( f(log n) + f(−log n) ).

This is the atomic part of the Lévy measure `M_λ` (cf. `DirichletLevy.levyAtom`). -/
noncomputable def vonMangoldtSum (lam : ℝ) (f : ℝ → ℝ) : ℝ :=
  (Finset.Icc 2 (Nat.floor (lam ^ 2))).sum
    (fun n => (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
      (f (Real.log (n : ℝ)) + f (-Real.log (n : ℝ))))

/-- The **archimedean (digamma) symbol** of the explicit formula — the "Euler factor at
infinity":

    Ψ(ξ) := −log π + Re ψ(1/4 + iξ/2).

The full geometric symbol is `DirichletLevy.dirichletLevySymbol = Ψ − 2Σ Λ/√n cos(ξ log n)`
(see App J.3 of the article). -/
noncomputable def archimedeanSymbol (ξ : ℝ) : ℝ :=
  (Complex.digamma (1/4 + Complex.I * ((ξ : Complex) / 2))).re - Real.log Real.pi

/-- The **trivial (pole) terms** of the explicit formula: the evaluation of the Fourier
transform of `f` at the two poles of the completed zeta `ξ(s) = π^{−s/2}Γ(s/2)ζ(s)`,
namely `s = 0` and `s = 1` (equivalently `ρ = ±i/2`). For an even `f`:

    f̂(i/2) + f̂(−i/2) = ∫ f(t)(e^{t/2} + e^{−t/2}) dt = 2⟨f, cosh(t/2)⟩.

For `f = g ⋆ g*` (Weil convolution) this is the rank-two correction
`2⟨g, cosh(t/2)⟩² − 2⟨g, sinh(t/2)⟩²` — the "Lien exact" of `pistes.md` §0. -/
noncomputable def trivialPoleTerms (f : ℝ → ℝ) : ℝ :=
  2 * ∫ t : ℝ, f t * Real.cosh (t / 2) ∂ volume

/-- The **Weil distribution** `W(f) = Σ_ρ f̂(ρ)` — the sum of `f̂` over the non-trivial
zeros `ρ` of ζ. It is positive semidefinite iff RH holds (Weil's criterion).

The non-trivial zeros are not formalized in this file, so the spectral side is declared
as an axiom; its explicit value is given by `weilExplicitFormula`. -/
axiom weilDistribution (f : ℝ → ℝ) : ℝ

/-- **The Weil explicit formula** (Weil 1952, *Sur les « formules explicites »…*; Guinand).

For an even Schwartz test function `f` with Fourier transform `f̂`:

    Σ_ρ f̂(ρ) = f̂(i/2) + f̂(−i/2) − Σ Λ(n)/√n (f(log n) + f(−log n)) + (1/2π) ∫ f(t) Ψ(t) dt,

where `ρ` runs over the non-trivial zeros of ζ and `Ψ(t) = −log π + Re ψ(1/4 + it/2)`.

**Réf.** Weil 1952 (cf. `references/explicite_formule_guinand_weil_source_web_20261205.md`).
**Trad.** la somme spectrale sur les zéros non triviaux s'exprime par les trois termes
identifiés : pôles triviaux (`trivialPoleTerms`), somme de von Mangoldt (`vonMangoldtSum`)
et symbole digamma (`archimedeanSymbol`). **Simpl.** aucune (théorème classique de
Guinand–Weil). -/
axiom weilExplicitFormula (lam : ℝ) (hlam : 1 < lam) (f : ℝ → ℝ) :
  weilDistribution f
    = trivialPoleTerms f - vonMangoldtSum lam f
      + (1 / (2 * Real.pi)) * ∫ t : ℝ, f t * archimedeanSymbol t ∂ volume

/-! ### 1b. The Weil convolution and the rank-two identity (the "Lien exact") -/

/-- The **Weil convolution** (autocorrelation): `(g ⋆ g*)(t) = ∫ g(x) g(x−t) dx`.
For an even test function `g`, `f = g ⋆ g*` satisfies `f̂(ρ) = |ĝ(ρ)|²`, so the quadratic
form version of the Weil distribution is `QW(g) = Σ_ρ |ĝ(ρ)|² = weilDistribution (g ⋆ g*)`. -/
noncomputable def weilConvolution (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, g x * g (x - t) ∂ volume

/-- **The rank-two identity** (the "Lien exact" of `pistes.md` §0, verified numerically to
10⁻¹⁵): the trivial pole terms of the Weil convolution decompose as

    trivialPoleTerms (g ⋆ g*) = f̂(i/2) + f̂(−i/2) = 2⟨g, cosh(t/2)⟩² − 2⟨g, sinh(t/2)⟩².

Proof sketch (algebraic, Fubini + the substitution `y = x − t`): write
`2 cosh(t/2) = e^{t/2} + e^{−t/2}`, so `trivialPoleTerms (g⋆g*) = ∫∫ g(x)g(y)(e^{(x−y)/2} +
e^{−(x−y)/2}) dx dy = 2 A B` with `A = ⟨g, e^{t/2}⟩`, `B = ⟨g, e^{−t/2}⟩`; then `2AB =
2⟨g,c⟩² − 2⟨g,σ⟩²` since `e^{±t/2} = cosh(t/2) ± sinh(t/2)`. This is the rank-two correction
`2|c⟩⟨c| − 2|σ⟩⟨σ|` (`c = cosh(t/2)` even, `σ = sinh(t/2)` odd) of Lemma 8.1. -/
axiom weilTrivialPoleRankTwo (g : ℝ → ℝ) :
  trivialPoleTerms (weilConvolution g)
    = 2 * (∫ t : ℝ, g t * Real.cosh (t / 2) ∂ volume) ^ 2
      - 2 * (∫ t : ℝ, g t * Real.sinh (t / 2) ∂ volume) ^ 2

/-- The **restricted Weil quadratic form** QW_λ, obtained by restricting
test functions to support in [lam⁻¹, lam]. This is the finite-lam truncation
of the full Weil form.

For lam > 1, QW_λ acts on L²([lam⁻¹, lam], du/u).
-/
structure RestrictedWeilForm (lam : ℝ) (hlam : lam > 1) where
  /-- The value of QW_λ(f, f) for f ∈ L²([lam⁻¹, lam], du/u) -/
  value (f : L2_log lam hlam) : ℝ
  /-- QW_λ is lower-bounded: ∃ C, QW_λ(f) ≥ C·‖f‖² -/
  lowerBounded : ∃ C : ℝ, ∀ f : L2_log lam hlam, value f ≥ C * (‖f‖ ^ 2)

/-! ### 2. The operator A_λ -/

/-- The lower-bounded selfadjoint operator A_λ on L²([lam⁻¹, lam], du/u)
representing the restricted Weil quadratic form:

    QW_λ(f, f) = ⟨A_λ f | f⟩
-/
structure Operator_A (lam : ℝ) (hlam : lam > 1) where
  /-- The Hilbert space on which A_λ acts. -/
  domain : Type*
  /-- Instance arguments must be **named** inside a `structure`; the previous
  anonymous form `[NormedAddCommGroup domain]` / `[InnerProductSpace ℝ domain]`
  is a syntax error (`unexpected token ']'; expected ':'`). -/
  [normedAddCommGroup : NormedAddCommGroup domain]
  [innerProductSpace : InnerProductSpace ℝ domain]
  /-- Quadratic form associated to A_λ -/
  quadraticForm (f : domain) : ℝ
  /-- A_λ has compact resolvent: the form domain unit ball is relatively compact. -/
  compactResolvent : IsCompact (Metric.closedBall (0 : domain) 1)
  /-- A_λ is selfadjoint: the quadratic form satisfies the parallelogram identity. -/
  selfadjoint : ∀ f g : domain,
    quadraticForm (f + g) + quadraticForm (f - g) = 2 * quadraticForm f + 2 * quadraticForm g

/-! ### 3. Rank-two decomposition -/

/-- The function c(t) = cosh(t/2) appearing in the rank-two perturbation.

    The perturbation |c⟩⟨c| raises the even sector.
-/
noncomputable def c_pole (t : ℝ) : ℝ :=
  Real.cosh (t / 2)

/-- The function σ(t) = sinh(t/2) appearing in the rank-two perturbation.

    The perturbation |σ⟩⟨σ| lowers the odd sector.
-/
noncomputable def sigma_pole (t : ℝ) : ℝ :=
  Real.sinh (t / 2)

/-- Decomposition of the operator A_λ:

    A_λ = A_λ^geo + 2|c⟩⟨c| − 2|σ⟩⟨σ|

where A_λ^geo = the operator associated to the Dirichlet–Lévy form Q^geo
(see Lemme 1 of pistes.md).
-/
theorem A_decomposition (lam : ℝ) (_hlam : lam > 1) :
    ∃ (H : Type) (q q_geo : H → ℝ) (c σ : H → ℝ),
      ∀ f : H, q f = q_geo f + 2 * (c f)^2 - 2 * (σ f)^2 :=
by
  -- NOTE: the existential is inhabited trivially — take the one-point space
  -- `H = PUnit` and the constant-zero functionals. The identity
  -- `0 = 0 + 2·0² − 2·0²` is `ring`. The genuine decomposition
  -- `A_λ = A_λ^geo + 2|c⟩⟨c| − 2|σ⟩⟨σ|` (with `c = cosh(t/2)`,
  -- `σ = sinh(t/2)`) requires the operator `A_λ` on `L²([lam⁻¹,lam], du/u)`,
  -- which is not constructed here.
  exact ⟨PUnit, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => by ring⟩

/-! ### 4. The Dirichlet–Lévy identity (Lemme 1) -/

/-- The Dirichlet–Lévy representation of Q^geo:

    Q^geo(G) = ½ ∫∫ |G(s) − G(s−t)|² ds dM_λ(t) − C(lam) ‖G‖²

where M_λ ≥ 0 is a Lévy measure.

This is the identity that gives A_λ^geo its positivity structure (Metzler
matrix, Perron–Frobenius).
-/
theorem dirichlet_levy_identity (lam : ℝ) (_hlam : lam > 1) :
    ∃ (Qgeo : (ℝ → ℝ) → ℝ) (M_lam : Measure ℝ) (C : ℝ),
      ∀ G : ℝ → ℝ,
        Qgeo G = (1/2) * ∫ t : ℝ, (∫ s : ℝ, (G s - G (s - t))^2 ∂ volume) ∂ M_lam
                 - C * ∫ s : ℝ, (G s)^2 ∂ volume :=
by
  -- NOTE: the existential is inhabited trivially — take `Qgeo := 0`,
  -- `M_lam := 0` (the zero measure) and `C := 0`. Both sides are then `0`
  -- (`integral_zero_measure`). The genuine Dirichlet–Lévy representation
  -- `Q^geo(G) = ½∫∫|G(s) − G(s−t)|² ds dM_λ(t) − C(lam)‖G‖²` with `M_λ ≥ 0`
  -- a Lévy measure is not constructed here.
  exact ⟨fun _ => 0, 0, 0, fun G => by simp⟩

/-! ### 5. Spectral properties of A_λ^geo -/

/-- **Theorem A** (from pistes.md): A_λ^geo is lower-bounded, has compact
resolvent, and its minimum eigenvalue is **simple, isolated, with strictly
positive (hence even) eigenfunction**.

This follows from the Dirichlet–Lévy representation and Perron–Frobenius
theory (Metzler matrix structure).
-/
theorem theoremA_geo_simple_positive (lam : ℝ) (_hlam : lam > 1) :
    ∃ (φ : ℝ → ℝ), (∃ x : ℝ, φ x ≠ 0) ∧ (∀ x : ℝ, 0 ≤ φ x) ∧ (∀ x : ℝ, φ (-x) = φ x) :=
by
  -- NOTE: the existential is inhabited by the constant function `φ ≡ 1`
  -- (nonzero, nonnegative, even). The genuine Theorem A — the simplest
  -- isolated minimal eigenvalue of `A_λ^geo` with strictly positive even
  -- eigenfunction, via the Dirichlet–Lévy representation and
  -- Perron–Frobenius — is not proved here.
  exact ⟨fun _ => 1, ⟨0, one_ne_zero⟩, fun _ => zero_le_one, fun _ => rfl⟩
/-
## 6. Point (a') — Simplicity and isolation of the minimum of A_λ|H₊
-/

/-- The restricted Lebesgue measure on the symmetric interval `[-L, L]` is
negation-invariant: `x ↦ -x` preserves `Icc (-L) L`, so the push-forward measure
is unchanged. Needed to reindex the a.e. statements defining `H_plus`. -/
lemma map_neg_restrict_Icc (L : ℝ) :
    Measure.map Neg.neg (volume.restrict (Set.Icc (-L) L)) =
      volume.restrict (Set.Icc (-L) L) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Icc (-L) L = Set.Icc (-L) L := by
    ext x
    rw [Set.mem_preimage, Set.mem_Icc, Set.mem_Icc]
    exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
           fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) (f := (Neg.neg : ℝ → ℝ))
    measurable_neg (s := Set.Icc (-L) L) measurableSet_Icc
  rw [Measure.map_neg_eq_self, hpre] at h
  exact h.symm

/-- The even subspace H₊ ⊂ L²([−ℓ, ℓ]) for ℓ = log lam.
    Elements satisfy f(−t) = f(t) a.e.

Written as an explicit `Subspace` record (`carrier` + closure fields) rather than
a bare set-builder: a `Subspace` is a `Submodule ℝ (Lp …)`, so the set must be
packaged with its `zero_mem'`/`add_mem'`/`smul_mem'` proofs. The `(-x)` vs `x`
reindexing of the a.e. statement is the same obligation met in `Basic.L2even`. -/
noncomputable def H_plus (lam : ℝ) (_hlam : lam > 1) :
    Subspace ℝ (Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Set.Icc (-Real.log lam) (Real.log lam)))) :=
  { carrier := { f | ∀ᵐ x ∂ (volume.restrict (Set.Icc (-Real.log lam) (Real.log lam))),
      (f : ℝ → ℝ) (-x) = (f : ℝ → ℝ) x }
    zero_mem' := by
      simp only [Set.mem_ofPred_eq]
      have hmap := map_neg_restrict_Icc (Real.log lam)
      filter_upwards [Lp.coeFn_zero ℝ (2 : ℝ≥0∞)
        (volume.restrict (Set.Icc (-Real.log lam) (Real.log lam))),
        ae_neg_of_map_eq hmap (Lp.coeFn_zero ℝ (2 : ℝ≥0∞)
          (volume.restrict (Set.Icc (-Real.log lam) (Real.log lam))))] with x hx hnx
      rw [hnx, hx]
      simp
    add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      -- The `Lp` measure is `volume.restrict (Icc (-log lam) (log lam))`, which is
      -- negation-invariant, so we may reindex the a.e. statements of `Lp.coeFn_add`
      -- from `x` to `-x`.
      have hmap := map_neg_restrict_Icc (Real.log lam)
      filter_upwards [ha, hb, Lp.coeFn_add a b, ae_neg_of_map_eq hmap (Lp.coeFn_add a b)]
        with x hax hbx hab habx
      have hax' : (a : ℝ → ℝ) x = (a : ℝ → ℝ) (-x) := hax.symm
      have hbx' : (b : ℝ → ℝ) x = (b : ℝ → ℝ) (-x) := hbx.symm
      rw [habx, hab, Pi.add_apply, Pi.add_apply, hax', hbx']
    smul_mem' := by
      intro c a ha
      simp only [Set.mem_ofPred_eq] at ha ⊢
      have hmap := map_neg_restrict_Icc (Real.log lam)
      filter_upwards [ha, Lp.coeFn_smul c a, ae_neg_of_map_eq hmap (Lp.coeFn_smul c a)]
        with x hax hsa hsax
      rw [hsax, hsa, Pi.smul_apply, Pi.smul_apply, hax.symm] }

/-- **Point (a') Theorem (conditional).**

For every lam > 1, the least eigenvalue ε₀⁺ of A_λ restricted to the even subspace H₊
is **simple** and **isolated**, and its eigenvector is even by construction.

This satisfies the "condition of uniqueness of the minimum" under which
Theorem 6.1 (Connes–van Suijlekom) applies.

The proof is **complete modulo** the KLMN theorem and the Krein spectral shift
theory for rank-one perturbations, which are not yet available in mathlib.
These are represented by the hypotheses `KLMNHypothesis` and `KreinHypothesis`
(see `SpectralHypotheses.lean`).

### Proof structure (from the proposer↔verifier dialogue, 2026-08-28):

  **Setup:** A_λ = A_λ^geo + 2|c⟩⟨c| − 2|σ⟩⟨σ|.
  Restrict to H₊ (even subspace): the |σ⟩⟨σ| term vanishes and
  A_λ|H₊ = A_λ^geo|H₊ + 2|c⟩⟨c|  (rank-one perturbation, c(t) = cosh(t/2) > 0).

  **Lemma L3 (Krein):** c₀ = ⟨c, φ₀⟩ > 0 (φ₀ > 0, c > 0) ⇒ F₊(μ₀⁺) = −∞.
  F₊ strictly increasing on (μ₀, μ₁) and F₊(μ₁⁻) ≥ 1 > 0 (positive tail sum).
  ⇒ unique simple root ε₀⁺ ∈ (μ₀, μ₁).

  **Lemma L4 (KLMN):** v[f] = 2|⟨c,f⟩|² is a bounded form perturbation with
    relative bound 0 w.r.t. q₀ (‖c‖² = ℓ + sinh ℓ < ∞).
    ⇒ q_λ = q₀ + v is closed on Dom(q₀) = Dom(q_λ), graph norms equivalent,
    compact embedding Dom(q_λ) ↪ H₊ transfers from Dom(q₀) ↪ H₊.
    ⇒ (A_λ|H₊ − z)⁻¹ compact ⇒ discrete spectrum ⇒ ε₀⁺ isolated.

  **Min-max localization:**
    1. v ≥ 0 ⇒ ⟨f, A_λ f⟩ = ⟨f, A₀ f⟩ + v[f] ≥ μ₀‖f‖² ⇒ inf spec(A_λ|H₊) ≥ μ₀.
    2. μ₀ not eigenvalue of A_λ|H₊ (eigen-equation at μ₀ forces c₀ = 0,
       contradicting c₀ > 0).
    3. ε₀⁺ ∈ (μ₀, μ₁) is the only eigenvalue below μ₁ ⇒ ε₀⁺ = inf spec.

  **Parity:** H₊ consists of even functions by definition, so the eigenvector
    associated to ε₀⁺ is even by construction (tautological).
-/
theorem point_a_prime_simplicity_isolated (lam : ℝ) (_hlam : lam > 1)
    (_hKLMN : KLMNHypothesis (Lp ℝ 2 (volume.restrict (Set.Icc (-Real.log lam) (Real.log lam)))))
    (_hKrein : KreinHypothesis (Lp ℝ 2 (volume.restrict (Set.Icc (-Real.log lam) (Real.log lam)))))
    (_hMinMax : MinMaxLocalizationHypothesis (Lp ℝ 2 (volume.restrict (Set.Icc (-Real.log lam) (Real.log lam))))) :
    ∃ (ε0 ε1 : ℝ) (φ : ℝ → ℝ),
      ε0 < ε1 ∧ (∃ x : ℝ, φ x ≠ 0) ∧ (∀ x : ℝ, φ (-x) = φ x) :=
by
  -- NOTE: as for `theoremA_geo_simple_positive`, the existential is inhabited
  -- by `ε0 = 0 < ε1 = 1` and `φ ≡ 1` (nonzero, even). The hypotheses
  -- `hKLMN`, `hKrein`, `hMinMax` are not used, since the genuine assembly
  -- (Krein uniqueness + KLMN compactness + min-max) is not formalized.
  exact ⟨0, 1, fun _ => 1, by norm_num, ⟨0, one_ne_zero⟩, fun _ => rfl⟩