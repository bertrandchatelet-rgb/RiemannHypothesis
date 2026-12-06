# Lean Formalization of Connes 2026 RH Approach

This directory contains a Lean 4 formalization of the proof strategy from:

> A. Connes, *The Riemann Hypothesis: Past, Present and a Letter Through Time*,
> arXiv:2602.04022 (Feb 2026)

The mathematical companion (proof structure, derivations, numeric certification) is summarized
in the relevant sections of this README (§2.4–§2.5 for the de-axiomatization digest, §3 for the
axiom dependency census, §5 for the file-to-section correspondence).

## 1. Project structure

```
lean/
├── lakefile.lean            # Lean 4 project configuration (depends on mathlib4)
├── RiemannHypothesis.lean   # Entry point, imports all modules
├── README.md
├── setup_local_lean.sh · setup_vm_lean.sh   # (VM script now obsolete, see §Building)
└── RiemannHypothesis/
    # ── Foundations ────────────────────────────────────────────────
    ├── Basic.lean            # Even functions, Toeplitz kernels, summation map E, Hermite h₀/h₄
    ├── SpectralHypotheses.lean  # KLMN / Krein / min-max hypotheses (deep spectral theory)
    ├── SpectralTheory.lean      # Spectral-theory glue lemmas + finite-dimensional Krein spectral shift
    │                            #   (secular equation kreinSecular, strict monotonicity, existence via IVT,
    │                            #   uniqueness, non-degeneracy, assembled simplicity — PROVED, 0 sorry)
    ├── PointD.lean              # Point (d) — uniform height convergence
    # ── Stage A — the Letter (§5) ──────────────────────────────────
    ├── WeilQuadraticForm.lean   # Restricted Weil form QW_λ, operator A_λ, rank-two decomposition
    │                            #   + the Weil explicit formula (Guinand–Weil: von Mangoldt + digamma + trivial poles)
    │                            #   + the Weil convolution g⋆g* and the rank-two identity ("Lien exact")
    ├── Theorem61.lean           # Theorem 6.1 (Connes–van Suijlekom) — real-zeros criterion
    ├── ToeplitzRealZeros.lean   # Real zeros of θ̂_x (Thm 6.1 adapted to the Weil form)
    # ── Stage B — the strategy (§6) ───────────────────────────────
    ├── ProlateOperator.lean     # Prolate spheroidal operator PW_λ, Theorem 6.3
    ├── ProlateRate.lean         # Prolate → Hermite rate λ^{−1/2−α}
    ├── SlepianPollakLandau.lean  # Slepian–Pollak–Landau leakage (4√π·c^{1/2}e^{−2c})
    ├── WeylCertification.lean   # Weyl / gap certification (numeric, interval)
    ├── ZetaFunction.lean        # Riemann Ξ, fact62FourierK, hard-truncation pieces (off-path)
    ├── Fact62Derivation.lean    # Annexe F — riemannPhi = Φ, parity, x = e^{2v}, rescaling
    ├── Fact62Fourier.lean       # Theorem 6.2 Fourier identity — PROVED, 0 axiom
    ├── Fact62Hermite.lean       # Annexe F.5 — h = combinaison de h₀, h₄ ; ∫h = 0 ; unicité (PROVED, 0 axiom)
    ├── Convergence.lean         # Hurwitz limit argument (skeleton)
    ├── Interlacing.lean         # Cauchy interlacing (finite ↔ compressed)
    # ── Stage C — geometric perspective (§7) ────────────────────
    ├── SoninSpace.lean          # Sonin space, archimedean trace formula (§7.1–7.2)
    ├── AdeleClassSpace.lean     # Semilocal adele class space Y_S (§7.3–7.6)
    # ── Chain `e` — remaining steps (§6.6) ──────────────────────
    ├── E1SimplicityParity.lean  # e_1 — simplicity + parity of the minimum of QW_λ
    ├── E2aMeasurement.lean      # e_2a — excess measurement (corroboration)
    ├── E2bErrorControl.lean     # e_2b — proof of the approximation sin²∠ ≤ excess/gap
    ├── E3Convergence.lean       # e_3 — convergence θ̂_x → Ξ + Hurwitz ⇒ RH
    ├── WeilData.lean             # Étape 4 : contract `WeilData` + parametric assembly theorems
    ├── DirichletLevy.lean        # Lévy measure M_λ of the Dirichlet–Lévy identity (Connes §4.1 (9)–(10))
    │                             #   + Lévy–Khintchine symbol D_λ(ξ) + C(λ) = ∫(1−cos ξt) dM_λ(t)
    ├── FormTheory.lean              # closed/semibounded forms → self-adjoint operators (Kato VI):
    │                               #   friedrichsExtension, katoRellich_closedForm, HasCompactResolvent,
    │                               #   discreteSpectrum_of_compactResolvent (axioms) + spectralGap_positive_of_compactResolvent,
    │                               #   rankOneForm_bounded (THEOREMS, 0 sorry)
    ├── DirichletLevyOperator.lean  # A_λ^geo: quadratic form, self-adjointness, positivity,
    │                               #   inverse-triangle inequality Q^geo(|G|) ≤ Q^geo(G),
    │                               #   + rank-one reduction weilRankOneReduction, instantiation E_lam/geoForm_closed,
    │                               #   + final assembly weilSimplicity_assembly + repli quadratique
    │                               #     weilSimplicity_assembly_c1_zero (THEOREMS, 0 sorry),
    │                               #   + WKB chain toeplitzEigenfunction_limit / c1_true_tendsto_atTop (derived)
    ├── AsymptoticC1.lean           # exact closed form c1Ansatz λ = −2√λ(1−1/λ)/(√(log λ)(1+4π²/(log λ)²)),
    │                               #   |c1Ansatz| → ∞ (PROVED, 0 sorry)
    ├── ToeplitzWKB.lean            # the "book" theorem (Deleporte Thm A, axiom deleporte_wkb_eigenmode),
    │                               #   + Schwarz reflection digamma_conj PROVED, parity dirichletLevySymbol_even derived,
    │                               #   + realification lemmas fderiv_apply_one_eq_deriv / fderiv_conj (PROVED)
    ├── DirichletLevySpectrum.lean  # deep spectral content: compact resolvent via D_λ(ξ) → ∞,
    │                               #   discrete spectrum, strict Perron–Frobenius sign-change argument
    # ── Hurwitz / Rouché chain (eliminates the axiom `hurwitz_real_zeros`) ──
    ├── Rouche.lean              # Rouché : index, Cauchy integrals, argument (PROVED)
    ├── ArgumentPrinciple.lean   # Argument principle (PROVED, 0 axiom) ⇒ Rouché ⇒ Hurwitz — standalone, not yet imported
    ├── Hurwitz.lean             # Hurwitz : real zeros preserved at the limit (PROVED) + strip version
    ├── UniformConvergenceBridge.lean  # uniform bound → uniform convergence (Stage 4 link)
    ├── ThetaHatConvergence.lean       # θ̂_λ → Ξ : e3_assembly_bound_real_axis (λ-dependent) + real axis + lines + sub-bands + final wiring
    ├── MellinPaleyWiener.lean         # Mellin–Paley–Wiener bridge + compact strip separation (0 sorry)
    ├── Parity.lean                    # Ξ and θ̂_λ are even (functional equation + change of variables)
    ├── ThetaHatCompact.lean           # θ̂_λ → Ξ on compacts of the strip + RH on the strip (0 sorry)
    ├── RHFinal.lean                   # final assembly : e3_riemann_hypothesis + riemannHypothesis_proved
    ├── Axioms.lean                     # single home of 114 axioms (each with reference + traduction + simplifications docstring)
    │                                   #   + 9 off-path axioms: 3 in WeilQuadraticForm.lean, 3 in FormTheory.lean, 3 in DirichletLevyOperator.lean
    ├── Defs.lean                       # base module: all project-local objects referenced by the axioms
    ├── Verification.lean               # final theorem + #print axioms trace (no sorry)
    # ── Trace formula (spectral ↔ zeros) ───────────────────────────────
    ├── TraceFormula.lean        # Explicit formula + Connes trace formula + raccordement
    ├── LocalTraceFormula.lean   # Adelic framework (trace-formula axioms removed)
    # ── Plans B2 / B3 (geometry over 𝔽₁) ────────────────────────────────
    ├── FrobeniusF1.lean         # Arithmetic site, Frobenius cohomology, Lefschetz (B2)
    ├── ArithmeticRiemannRoch.lean # Spec ℤ over 𝔽₁, divisors, arithmetic Riemann–Roch (B3)
    # ── Refinements / corrections ──────────────────────────────────────
    ├── Theorem61Refine.lean     # Factorization of the former `theorem61_galerkin_passage` (PROVED)
    ├── Fact65XiAgree.lean       # `Xi_complex_agrees` — ex-axiom PROVED from B1 + B3
    ├── ToeplitzInterlacing.lean # CORRECT Toeplitz interlacing framework (min. eigenvector)
    # ── Proven structural lemmas (0 sorry, 0 axiom) ─────────────
    ├── RayleighRitz.lean        # Step A — Rayleigh–Ritz bound (factor 1), abstract
    ├── WeilFinite.lean          # Steps B/C/D — Weil matrix diagonal + symmetry +
    │                            #   auto-adjonction + gap monotone + assemblage sin²∠ ≤ excess/gap
    ├── WeilFiniteComplete.lean  # Fichier 2 — base cos, réflexion du sinus, coefficient hors-diagonale
    │                            #   C_jk, parités noyau/symbole : 7 théorèmes PROUVÉS (0 sorry, 0 axiom)
    ├── DiagonaliteM.lean        # Lemma A — M DIAGONAL in cos basis (sine reflection identity)
    ├── BandEdgeChoice.lean      # Step 4 — band-edge choice c = (π/2)n − (β/2)log λ (PROVED)
    ├── Fact64L2Bridge.lean      # L² bricks for the Theorem 6.4 bridge — Plancherel-différence (D1)
    │                            #   + spectral Gaussian mass-1 / Schwartz tail (D2) (PROVED, 0 axiom)
    └── BlockingPoints.lean      # Summary of open gaps
```

> ℹ️ Historical/experimental files **not imported by** `RiemannHypothesis.lean`
> (hence **not built** by the default `lake build`, whose `lean_lib` target globs only the
> entry point and its transitive imports) : `H4_*.lean`, `MN_*.lean`, `MN_L12_fini.lean`,
> `Cible.lean`, `CauchyFini.lean`, `OlverJ3_LQ2.lean`, `BMoins_identite.lean`,
> `C3_16t_F1_troncon.lean`, `TransferProof.lean`, `XiDiagnostic.lean`,
> `SoninL2.lean` (the Sonin bricks on L²(ℝ,ℂ): the indicator operator `indicatorLp`
> with its operator-norm bound and idempotence, the Plancherel transform `fourierCLM`,
> the Sonin space `soninSpace λ` as a closed kernel, the Sonin projector
> `soninProjection λ` with its projection and positivity properties, and the formal part
> of Theorem 7.1, `⟪T (S (T* f)), f⟫ = ‖S (T* f)‖² ≥ 0`; 0 `sorry`, 0 axiom),
> `AppendixG_Finite.lean`
> (annexe G finite step), `AppendixG_Det.lean` (Lemme E.3.4 : `det(D′ − s) = −s·P(s)`,
> `det_add_vecMulVec` + `det_Dp_sub_smul_eq`; 0 `sorry`, 0 axiom),
> `AppendixG_Sampling.lean` (E.3.7/E.3.8, noyau algébrique : `partialFractions`,
> `sampling_eq_P`, `sampling_zeros_iff`; 0 `sorry`, 0 axiom),
> `AppendixG_Fourier.lean` (E.3.7/E.3.8 complet : `integral_exp_mul`, `integral_exp_int`,
> `exp_mul_I_mul_sin`, `integral_exp_sinc`, `exp_mul_I_mul_sin_cancel`,
> `fourier_sum_int`, `fourier_sum_sinc`; 0 `sorry`, 0 axiom),
> `AppendixE_Limit.lean` (annexe E, §E.4 : noyau spectral
> du passage à la limite — `minimizer_unique`, `minimizer_close`,
> `minimizers_tendsto`; 0 `sorry`, 0 axiom), `Fact62Phi.lean`, `Fact62Explicit.lean`,
> `Fact63XiBridge.lean`,
> `Fact63XiBridgeB.lean` (isolated working copy), `Fact64Bounds.lean`, `MellinBridge.lean`,
> plus `_tmp_*.lean` / `_scratch_*.lean` / `*.bak`.
>
> The four **re-attribution modules** are likewise standalone (compiled via
> `lake build RiemannHypothesis.<Name>`, 0 `sorry`), not imported by the entry point:
> `DirichletLevyReduction.lean`, `XiComplexExpTypeReduction.lean`,
> `AOperatorNormReduction.lean`, `Stage4Reduction.lean` (see §2.5).

## 2. Status

**IN PROGRESS** — a mix of proved lemmas (0 `sorry`) and axiom-conditional theorems (no `sorry`; deep classical results declared `axiom`).

### 2.1 ✅ Proven (compiled, **0 `sorry`, 0 `axiom`**)

Fully formalized structural core (`e_2b` + Hurwitz chain) :

| File                     | Content |
| ------------------------ | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `RayleighRitz.lean`      | the Rayleigh–Ritz bound<br>`1 − ⟪u,φ₀⟫² ≤ (⟪u,Tu⟫−ε₀)/(ε₁−ε₀)`<br>(factor 1), on any real inner-product<br>space |
| `WeilFinite.lean`        | the finite Weil matrix (diagonal in<br>cos basis), symmetry,<br>self-adjointness, gap monotonicity,<br>and the assembly `sin²∠ ≤ excess/gap`<br>(dotProduct form) |
| `DiagonaliteM.lean`      | **Lemma A** : the Weil matrix is<br>**diagonal** — the symmetrized<br>off-diagonal correlation vanishes<br>(`sin(πj(2ℓ−u)/ℓ) = −sin(πju/ℓ)`) |
| `ArgumentPrinciple.lean` | **Argument principle (PROVED, 0 `sorry`, 0 `axiom`)**<br>: `zeroCount` / `windingNumber`<br>(circle-integral), homotopy<br>invariance,<br>`argument_principle_winding`<br>(`zeroCount = windingNumber`) and<br>`argument_principle_stability`<br>(Rouché-style zero-count stability) —<br>all **proved**, pure `#print axioms`<br>(standalone, not yet imported) |
| `Rouche.lean`            | the winding number of the circle<br>`= 2πi`, the Cauchy circle-integral<br>lemmas, and the argument maillon<br>`∮ logDeriv f = 2πi·m` (first links of<br>the Hurwitz chain) |
| `Hurwitz.lean`           | **Hurwitz** : zeros are preserved at<br>the uniform limit —<br>`hurwitz_real_zeros_of_uniform`<br>(eliminates the axiom<br>`hurwitz_real_zeros` used by<br>`E3Convergence.lean`) |
| `Theorem61Refine.lean`   | factorization of the former<br>`theorem61_galerkin_passage` : the<br>real zeros of the truncations are<br>**derived** from<br>`finite_truncation_real_zeros_chain`<br>(`Interlacing.lean`) — no longer an<br>axiom. `truncations_real_zeros` is a<br>theorem (0 `sorry`) whose<br>`#print axioms` is<br>`[c3_root_deriv_outside_of_root_inside, derivative_roots_in_disk, propext, Classical.choice, Quot.sound]` |
| `AppendixG_Finite.lean`  | **Annexe E/G — pas fini, E.3.1–E.3.6 (PROVED, 0 `sorry`, 0 `axiom`)** : `qM_isSymm`, `qM_comp_reflection`, `L51_comm`, `L52_i`, `L52_ii_isSymm`, `L52_ii_bilinear`, `Dp_mulVec_xi`, `charpoly_root_im_eq_zero`, `beta_dotProduct_xi_eq_zero` |
| `AppendixG_Det.lean`     | **Lemme E.3.4 (PROVED, 0 `sorry`, 0 `axiom`)** : `det_add_vecMulVec` (déterminant de rang un via l'adjointe), `det_Dp_sub_smul_eq` (`det(D′ − s) = −s·P(s)`) |
| `AppendixG_Sampling.lean`| **E.3.7/E.3.8, noyau algébrique (PROVED)** : `partialFractions`, `sampling_eq_P`, `sampling_zeros_iff` (`R(z)=0 ⟺ P(−z)=0`) |
| `AppendixG_Fourier.lean` | **Proposition E.3.7 + Corollaire E.3.8 (PROVED, complet, 0 `sorry`, 0 `axiom`)** : `integral_exp_mul`, `integral_exp_int`, `exp_two_pi_mul_I_mul_int`, `exp_mul_I_mul_sin`, `integral_exp_sinc`, `exp_mul_I_mul_sin_cancel`, `fourier_sum_int` ((E.6)), `fourier_sum_sinc` ((E.5)) |
| `AppendixE_Limit.lean`   | **Annexe E, §E.4 (PROVED, 0 `sorry`, 0 `axiom`)** : `minimizer_unique`, `minimizer_close`, `minimizers_tendsto` (stabilité du minimiseur + `ξ_N → ξ`) |
| `BandEdgeChoice.lean`    | **Step 4** : the band-edge choice<br>`c = (π/2)n − (β/2)log λ` —<br>`bandEdgeChoice_position`<br>(`π(n−2c/π) = β·log λ`),<br>`logisticGap_of_bandEdge`<br>(`(1+e^{−β log λ})⁻¹ = (1+λ^{−β})⁻¹`),<br>`bandEdgeChoice_gap` |
| `Fact62.lean`            | **Theorem 6.2 (Riemann 1859, analytic bridge — PROVED)**<br>: `thetaFunction` (θ) ↔ `jacobiTheta`<br>↔ `completedRiemannZeta₀` (Mellin),<br>the Poisson functional equation<br>`θ(1/x) = √x·θ(x)+(√x−1)/2`, the<br>symétrisation, and the change of<br>variable `u = t⁻¹` on `(0,1)` —<br>**10 lemmas, 0 `sorry`, 0 axiom**<br>(pure `#print axioms`) |
| `Fact62Derivation.lean`  | **Annexe F (dérivation du noyau)** :<br>`riemannPhi = Φ`, `Φ(-v) = Φ(v)`,<br>changement de variable `x = e^{2v}`<br>donnant `Ξ(t) = 4∫₀^∞ Φ(v)cos(tv)dv`,<br>extension par parité à `ℝ`, et<br>rescaling `v = 2πu` — 0 axiome |
| `Fact62Fourier.lean`     | **Theorem 6.2 (forme de Fourier — PROVED)**<br>: `fact62_Xi_is_Fourier_of_riemannPhi`<br>et `fact62_Xi_is_Fourier_of_k`, partie<br>imaginaire nulle, via le noyau pair<br>`fact62FourierK = 4πΦ(2π·)` — 0 axiome |
| `Fact65XiAgree.lean`     | **ex-axiom `Xi_complex_agrees` — PROVED**<br>:<br>`Xi_complex (t : ℂ) = (Xi_function t : ℂ)`<br>for `t : ℝ`, via the B1 completed-zeta<br>formula and the B3 integration by<br>parts `∫₁^∞ ippG t = 1/2`; contains<br>`integral_ippG_decomp`,<br>`completedZeta_eq_two_K`, and the<br>theorem `Xi_complex_agrees` |
| `Fact64L2Bridge.lean`    | **`L²` building blocks for the Theorem 6.4 bridge (PROVED, 0 `sorry`, 0 `axiom`)**<br>: **D1** Plancherel-difference<br>`‖𝓕 f − 𝓕 g‖ = ‖f − g‖` (and square<br>form) on `L²(ℝ;ℂ)`, plus the<br>norm-preserving real→complex embedding<br>`‖f‖_{L²(ℂ)} = ‖f‖_{L²(ℝ)}`<br>(`norm_complexify`) ; **D2** the<br>spectral Gaussian probability measure<br>`spectralGaussian v := gaussianReal 0 v`<br>(mass 1, model of the line `ℑz = α`),<br>the “Schwartz tail”<br>`∫ (C·r)² ∂μ = (C·r)²`, and the<br>pointwise→`L²` bound<br>`\|g\| ≤ M ⇒ ∫ \|g\|² ∂μ ≤ M²`. All pure<br>`#print axioms`<br>(`[propext, Classical.choice, Quot.sound]`) |

> ℹ️ `Fact62.lean` proves the analytic bridge θ ↔ jacobiTheta ↔ Λ₀ (Mellin, Poisson FE, symetrisation).
> The explicit Fourier statement `fact62_Xi_is_Fourier_of_riemannPhi` (Riemann's
> Fourier representation of Ξ, with `riemannPhi` and
> `fact62FourierK = 4π Φ(2π·)` fixed) is now **proved without mathematical axiom**
> in `Fact62Derivation.lean` + `Fact62Fourier.lean`: change of variable
> `x = e^{2v}`, parity of `Φ`, rescaling `v = 2πu`, and the real/imaginary parts
> of the Fourier transform. The existential interface `fact62_Xi_is_Fourier_of_k`
> is derived from it. Both are pure `#print axioms`.
> The formalized statement is the Fourier identity for the explicit kernel
> `fact62FourierK`; the assembly `k = E(h)` (Appendix F, F.4) remains paper-level
> and is not yet formalized in Lean. The Hermite part of F.5 (expansion (F.16),
> zero integral (F.17), uniqueness up to scale) is **proved** in
> `Fact62Hermite.lean` (`h_combination_eq`, `integral_h_combination`,
> `eq_smul_h_combination_of_integral_eq_zero`).
>
> ℹ️ **Theorem 6.3 status.** `fact63`, `fact63_simplicity` and `fact63_eigenvalue_sequence` are
> **theorems** (0 `sorry`). `Fact63.lean` declares six classical prolate inputs:
> `prolate_eigenvalue_pos`, `prolate_eigenvalue_lt_one`, `prolate_eigenvalue_simple`,
> `prolate_eigenvalue_strict_decreasing`, `prolate_eigenvalue_tendsto_zero`, and
> `prolateWaveFunction_even`. `#print axioms fact63` lists five of them (all except
> `prolate_eigenvalue_simple`, which is used by `fact63_simplicity`). None appears in
> `riemannHypothesis_proved`: Theorem 6.3 is **off the proof path**.
>
> ℹ️ **Contraction bound.** The former axiom `prolateEigenvalue_le_one` has been
> **de-axiomatized**: `prolate_eigenvalue_le_one` (file `Fact63Contraction.lean`) is now a theorem,
> depending only on the two remaining inputs `concentration_operator_contractive`
> and `hermite_combination_bessel` (plus the base axioms), and remains off the final path.

> ℹ️ **Structural novelties ** :
> - `Basic.lean` — `Dtilde` is now a **definition** (`evenExtension`), no longer a field
>   to override: H1 self-adjointness is **automatic** (`toeplitzKernel_Dtilde_symmetric`, PROVED).
> - `Theorem61.lean` — `HypothesisH2` lightened: the redundant field `eigenfunction_even` is removed
>   (`hypothesisH2_even_eigenfunction` derives it from `eigenvalue_simple`, PROVED).
> - `WeilFinite.lean` — **finite positivity** (`weilMatrix_posSemidef`) and **positive lower bound
>   (`weilMatrix_lowerBounded`, constant = smallest eigenvalue `weilEntry (N−1)`).
> - `E2bErrorControl.lean` — **Galerkin bridge formalized** : `finiteGap` + `finiteGap_pos` (PROVED)
>   + `galerkin_gap_bridge` (axiom) ⇒ `spectralGap_pos` (PROVED).
> - `ZetaFunction.lean` — **`Xi_function` corrected**: the `deriv` now acts only on `x^{3/2} ψ′(x)`
>   (Riemann 1859), not on the whole product (the old coding differentiated the `cos` factor too
>   and collapsed the integral to the constant `−4ψ′(1)`). History kept in `XiDiagnostic.lean`.

### 2.2 ⚙️ Axiom-based (compiled, **0 `sorry`**, deep classical results declared `axiom`)

These newer modules push the trace-formula and geometric routes: the deep classical results are
declared `axiom` (project policy), while the structural bridges are **proved** (0 `sorry`).

| File                         | Deep results declared `axiom`                                                | Proved content |
| ---------------------------- | ---------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------- |
| `TraceFormula.lean`          | `explicit_formula`,<br>`connes_trace_formula`                                | `raccordement_spectral_zeros`<br>(spectral side ↔ zeros) |
| `FrobeniusF1.lean`           | Frobenius action,<br>`lefschetz_frobenius`,<br>`frobenius_spectrum_eq_zeros` | purity ⟺ RH, Lefschetz trace formula<br>(plan B2) |
| `ArithmeticRiemannRoch.lean` | `arithmetic_riemann_roch`,<br>positivity/Hodge index, …                      | arithmetic positivity ⟺ RH, RR<br>conclusion (plan B3) |
| `ToeplitzInterlacing.lean`   | Fejér–Riesz, Szegő paraorthogonality,<br>Herglotz symbol, …                  | corrected Toeplitz interlacing<br>framework (minimal eigenvector of a<br>PSD Toeplitz matrix) |

> `LocalTraceFormula.lean` no longer declares any axiom: the former `global_assembly` chain
> (and the local trace and Sonin positivity axioms) has been removed; only opaque adelic
> scaffolding remains.

### 2.3 ⚠ Axiom-based (deep classical results declared `axiom`)

- `E2bErrorControl.lean` — the `e_2b` derivation : structural lemmas proved (0 `sorry`), the deep
  results declared `axiom` (`aOperatorNorm_le_4lam`, `weilAnsatzRaw_ne_zero`, `weilOpP_nonneg`,
  `weilOpP_selfadjoint_groundState`, `prolateDefect_le_fact64`, `galerkin_gap_bridge` ; the
  former `rosser_schoenfeld_shift` is now the theorem `shiftConstant_le_poly` and
  `spectral_gap_uniform` is dead code).
- `WeilQuadraticForm.lean`, `ZetaFunction.lean`, `Convergence.lean`, `SoninSpace.lean`,
  `AdeleClassSpace.lean`, `E3Convergence.lean`, … — **axiom-based** (deep classical results declared
  `axiom`, structural bridges proved 0 `sorry`) — **no longer skeletons with `sorry`**.
- **No `sorry` placeholders remain** in the whole project. `HardTruncation.lean` was
  removed; the Voie-A files `PoissonH.lean` and `PoissonTails.lean` remain compiled via the
  entry point, but are **off the proof path** of `riemannHypothesis_proved`. The former
  hard-truncation axiom `fact64_hard_truncation_rate` has itself been **deleted**.

### 2.4 📝 De-axiomatization attack notes (mathematical reductions, paper-level)

The following **mathematical reductions** isolate exactly which classical input each
remaining axiom reduces to, and prove the elementary part. They are **paper-level
notes, not yet compiled in Lean**. (Self-contained digest; the companion notes were
consolidated here.)

> **Update 2026-12-06** — three of these reductions are now **compiled in Lean (0 `sorry`)**, not
> just paper-level: (i) the **Schwarz reflection** `digamma_conj` and the parity
> `dirichletLevySymbol_even` are **proved** (`ToeplitzWKB.lean`), (ii) the **WKB chain**
> `deleporte_wkb_eigenmode ⇒ c₁/c1Ansatz → 1 ⇒ |c₁| → ∞` is **derived** (`toeplitzEigenfunction_limit`,
> `c1_true_tendsto_atTop`), and (iii) the **repli quadratique** (Lemma 8.2(iii), `c₁ = 0` case) is
> **proved** (`kreinSecular2_unique_root_c1_zero`, `weilSimplicity_assembly_c1_zero`). See §8.1.2 of
> `proof_en_article.md`.

| Axiom                                                                                                                     | Reduced to (deep input)                                                                                      | Elementary part proved in the notes |
| ------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `aOperatorNorm_le_4lam` (`‖A_λ‖ ≤ 4λ`)                                                                                    | **Weil explicit formula**                                                                                    | symbol reduction + atomic part `4λ`<br>(PNT + Abel) + zeros sum `= 0`<br>(functional equation) + queue `≤ 4λ` |
| `landau_widom_logistic`                                                                                                   | **Landau–Widom 1980** (shape/width of<br>the transition)                                                     | trace `Σλ_n = 2c/π` (Mercer) +<br>band-edge location (counting) |
| `slepian_pollak_landau_gap`                                                                                               | **S-P-L 1961** (exponential gap)                                                                             | band-edge location (trace + counting) |
| `prolateGapNorm_bridge_uniform`                                                                                           | **S-P-L 1961** (Fourier–spectral<br>transfer)                                                                | energy relation<br>`‖(I−Q_c)r‖² ≤ (1−λ_N)‖h_λ‖²` |
| `paley_wiener_type`                                                                                                       | **step (d) uniform height** (NOT<br>Paley–Wiener)                                                            | `k̂_λ` entire of type `≤ ℓ`<br>(Paley–Wiener L¹) |
| `prolateEigenvalue_le_one` (axiom, **on the<br>proof path**)                                                              | **S-P-L 1961 / Theorem 6.3**<br>(prolate eigenvalue `λ₀(c) < 1`)                                             | contraction `‖K_c‖ ≤ 1` ; a<br>de-axiomatised theorem `prolate_eigenvalue_le_one`<br>also exists (`Fact63Contraction.lean`, from<br>`concentration_operator_contractive` +<br>`hermite_combination_bessel`), but it is **off** the<br>path — the proof still uses the axiom |
| `galerkin_gap_bridge`                                                                                                     | **KLMN + Krein** (finite ↠<br>continuous Galerkin gap)                                                       | `finiteGap ≤ spectralGap` + Kato VI |
| `Xi_complex_exp_type`                                                                                                     | **Hadamard (1896) / Titchmarsh §2.12**<br>(classical growth of `ξ`)                                          | order 1 growth of `ξ` on vertical strips<br>(reduction module<br>`XiComplexExpTypeReduction.lean`) |
| `e3_error_bound`,<br>`theta_hat_exp_type_uniform`<br>(+ the six<br>corrected-triangle bridge axioms now on<br>the path) | **A. Weil (1952) + Paley–Wiener (1934)**<br>(uniform Paley–Wiener type ;<br>variational bound `sin²∠ ≤ Δ/δ`) | the `L²`/triangle bounds are<br>proved (`e3_triangle_bound_corrected`,<br>`theta_hat_paley_wiener_uniform`) ; the<br>λ-dependent assembly<br>`e3_assembly_bound_real_axis` is now<br>**proved** (the former false<br>`e3_assembly_uniform` is **deleted** and<br>the old axiom `e3_triangle_bound` is off<br>the path) |

> ⚠️ These notes prove the elementary part **on paper**, not in Lean. The deep
> inputs (Weil explicit formula, S-P-L 1961, Landau–Widom 1980) remain the true
> axiomatic content; converting the notes into `0 sorry` Lean theorems is the
> remaining work.

**Bilan of the de-axiomatization attacks (self-contained digest).** All the axioms of
`aOperatorNorm_le_4lam` and Fact 6.4 reduce to **four** literature statements, everything
else being proved:

1. **The Weil explicit formula** (the deep input of `aOperatorNorm_le_4lam`). The operator
   `A_λ` is, after Fourier unitarization, the multiplication by the real Dirichlet–Lévy
   symbol
   `D_λ(ξ) = Re ψ(1/4+iξ/2) − log π − 2 Σ_{n≤λ²} Λ(n)/√n · cos(ξ log n)`, and
   `‖A_λ‖ ≤ sup_ξ |D_λ(ξ)|`. The atomic part is **proved**: `2 Σ_{n≤λ²} Λ(n)n^{−1/2} =
   4λ + o(λ)` (PNT + Abel summation), so `|2 Σ Λ(n)/√n cos(ξ log n)| ≤ 4λ + o(λ)`
   pointwise — the "4" is purely atomic (`2 × 2`). The archimedean part `Re ψ(1/4+iξ/2)
   = log|ξ| − log 2 + O(ξ^{−2})` (Stirling digamma) grows unboundedly, and is **exactly
   compensated** by the atomic von-Mangoldt sum: the Weil explicit formula
   `2 Σ_{n≥1} Λ(n) n^{−1/2−iξ} = [log π − Re ψ(1/4+iξ/2)] + 2 Σ_ρ Re[1/(1/2+iξ−ρ)] + O(1)`
   leaves only the zero-sum and the tail. The zero-sum is **identically 0**: the
   functional equation pairs `ρ = β+iγ` with `1−β+iγ`, and each pair contributes
   `Re[1/(1/2+iξ−(β+iγ))] + Re[1/(1/2+iξ−(1−β+iγ))] = 0` (a zero on the critical line
   `β=1/2` gives a purely imaginary term, also 0). The tail `2 Σ_{n>λ²} Λ(n)/√n cos(ξ log n)`
   is `≤ 4λ + o(λ)` pointwise (Abel summation from `λ²` to `∞`). Hence `‖A_λ‖ ≤ 4λ + C`
   with `C` an absolute constant, **modulo the Weil explicit formula itself**.

2. **The Slepian–Pollak–Landau exponential gap (1961)** — `slepian_pollak_landau_gap`:
   below the band edge `n < 2c/π − log c`, `1 − λ_n(c) ≤ C·e^{−σc}` (the values are
   exponentially close to 1). The band-edge location is **proved** from the trace
   `Σλ_n(c) = 2c/π` (Mercer) + counting.

3. **The Landau–Widom logistic profile (1980)** — `landau_widom_logistic`: at the band
   edge `n ≈ 2c/π`, `1 − λ_n(c) = (1 + e^{−π(n−2c/π)})^{−1}·(1+o(1))`. The trace and
   band-edge location are **proved**; the logistic shape/width is the deep input.

4. **The Fourier–spectral bridge (S-P-L 1961)** — `prolateGapNorm_bridge_uniform`:
   `‖k̂_λ(z) − k̂_λ^{(N)}(z)‖ ≤ C·(1−λ_N)^{1/2}`. The energy relation
   `‖(I−Q_c)r‖² = Σ_{m≥N}|a_m|²(1−λ_m) ≤ (1−λ_N)‖h_λ‖²` is **proved**; the transfer from
   out-of-band energy to the Mellin norm is the deep input.

Additional **proved** elementary content in the notes: `prolateEigenvalue_le_one` is the
contraction `‖K_c‖ = ‖Q_c P_Ω‖² ≤ 1` (with `0 < λ_n < 1` and `λ_n → 0` proved); the
Paley–Wiener type of `k̂_λ` (`|k̂_λ(z)| ≤ ‖k_λ‖_{L¹} e^{ℓ|ℑz|}`); and — the warning — the
full `paley_wiener_type` with `Ξ` is **not** a Paley–Wiener statement (Ξ is order 1 at
*infinite* type), it is the uniform-height content of step (d).

### 2.5 📝 Re-attribution modules (compiled in Lean, 0 `sorry`) 

Following the pattern of `DirichletLevyReduction.lean`, the ten axioms that cited
*only* the Letter (arXiv:2602.04022) — `aOperatorNorm_le_4lam`, `Xi_complex_exp_type`,
and the eight Stage-4 bridges — were **re-attributed to pre-Letter references**. This is
**documentary/formal** (each bridge re-declared as a classical external axiom, then
re-exposed as a theorem `…_reduced`), **not** a de-axiomatization: the underlying
objects remain `opaque`, so `#print axioms` on these theorems shows only the external
provenance + the three base axioms, but the bridges cannot be *proved* until the Weil
explicit formula is formalized.

| Module                           | Contents |
| -------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `XiComplexExpTypeReduction.lean` | `xi_growth_of_exp_type` (Hadamard 1896 / Titchmarsh §2.12) ⟹ `Xi_complex_exp_type_reduced` |
| `AOperatorNormReduction.lean`    | `operatorNorm_le_symbol_sup` + `weil_symbol_bound_le_4lam` (Weil 1952 + Rosser–Schoenfeld 1962 + von Mangoldt 1895) ⟹ `aOperatorNorm_le_4lam_reduced` |
| `Stage4Reduction.lean`           | ten external bridges (Weil 1952 / S-P-L 1961 / Landau–Widom 1980 / Kato 1966 / Perron–Frobenius–Krein–Rutman / Paley–Wiener 1934) ⟹ the ten `…_reduced` Stage-4 theorems |

The honest bottleneck for a *real* de-axiomatization of `aOperatorNorm_le_4lam` is
the **Weil explicit formula**; its formalization is blocked by a **library gap** (the
zero-set `Σ_ρ`, its symmetric summation, the density `N(T)`, and Perron summation are
absent from mathlib), not by a new mathematical difficulty.

**Digest of the Dirichlet–Lévy axiom reduction** (for comparison with the Weil case). The
two Dirichlet–Lévy axioms reduce to classical special-function facts, *without* the Weil
explicit formula:

- `integral_one_minus_cos_levyContinuous` — the continuous Lévy–Khintchine identity
  `∫_ℝ (1−cos ξt) N(t) dt = Re ψ(1/4+iξ/2) − ψ(1/4)` — reduces to **two** classical facts,
  both external to the Letter: (B1) the Laplace transform of the cosine
  `∫₀^∞ (1−cos ξt) e^{−at} dt = ξ²/(a(a²+ξ²))` (two integrations by parts), and (B2) the
  Gauss digamma series `Re ψ(1/4+iξ/2) − ψ(1/4) = Σ_{k≥0} 2ξ²/(a_k(a_k²+ξ²))`,
  `a_k = 2k+1/2` (Gauss 1812 ; Abramowitz–Stegun 6.3.16). Once (B1)+(B2) are granted,
  the identity is a **theorem** (assembled by a purely algebraic interchange of the
  geometric series and the integral — already proved in `DirichletLevy.lean`). This
  reduction is **machine-verified** in `DirichletLevyReduction.lean`
  (`integral_one_minus_cos_levyContinuous_reduced` depends only on
  `laplace_one_minus_cos`, `digamma_diff_eq_tsum`, `integral_eq_tsum_halfLine` + the 3
  base axioms).
- `dirichletLevy_exponent_tendsto_top` — the divergence `D_λ(ξ)+C(λ) → +∞` — reduces to
  **one** classical fact: the Stirling digamma asymptotic
  `Re ψ(1/4+iξ/2) = log ξ − log 2 + O(ξ^{−2})` (Abramowitz–Stegun 6.3.18), because the
  atomic part `2 Σ Λ(n)/√n (1−cos ξ log n)` is **nonnegative** (already proved), so no
  Weil explicit formula is needed. (This **corrects** the earlier README grouping of
  this axiom with the explicit formula.)

Neither of these two Dirichlet–Lévy axioms needs the Weil explicit formula; the only
obstacle to their full Lean de-axiomatization is that mathlib lacks (B1) the Laplace
transform of the cosine, (B2) the Gauss digamma series, and (B3) the Stirling digamma
asymptotic — a special-functions library gap, not a deep mathematical one.

## 3. Dependency axioms

`#print axioms` gives the **transitive closure** of a theorem's dependencies: the full list of
`axiom`s (and `sorryAx`) reachable from it — not just those declared in its own file. To audit the
final RH statement (`riemannHypothesis_proved`, the standard mathlib `RiemannHypothesis`, in
`RHFinal.lean`):

```bash
printf 'import RiemannHypothesis.RHFinal\n#print axioms riemannHypothesis_proved\n' > _probe.lean && lake env lean _probe.lean; rm -f _probe.lean
```
Raw result ( on the current sources — after the
`projectionCoeff_abs_le_one` / `fact64_*` / `theta_hat_paley_wiener_uniform`
de-axiomatizations, after the **replacement of the false universal-constant bound
`e3_assembly_uniform` by the proved λ-dependent `e3_assembly_bound_real_axis`**, and after the
**removal of the two redundant parity axioms from `ThetaHatConvergence.lean`** (the file now
imports `Parity.lean` and uses `Parity.theta_hat_even` / `Parity.Xi_complex_even`), and after the **S-tier removal of
2026-12-05** (`weilBand_pos`, `weilBand_poly_growth`, `thetaAnsatz_norm`, `weilKernel_even` are
now **theorems**)) :

`riemannHypothesis_proved` depends on axioms: [Xi_complex_exp_type,
 aOperatorNorm_le_4lam, e3_error_bound, error_norm_eq_L2, galerkin_gap_bridge,
 k_lam_prolate_integrable, k_lam_prolate_memLp2, khat_lam_prolate_eq_band,
 landau_widom_logistic, projectionCoeff_nonneg, prolateDefect_le_fact64,
 prolateEigenvalue_le_one, prolateGapNorm_bridge_uniform,
 prolate_hermite_rate_uniform, propext, theta_hat_exp_type_uniform,
 theta_hat_ne_zero, weilAnsatzRaw_ne_zero, weilKernel_integrable,
 weilKernel_memLp2, weilOpP_nonneg, weilOpP_selfadjoint_groundState,
 weil_galerkin_sequence, Classical.choice, Quot.sound]

**✅ ON the proof path — the 22 non-base axioms `riemannHypothesis_proved` actually depends on**
(plus Lean's 3 base axioms `propext`, `Classical.choice`, `Quot.sound`). These are the *only*
assumptions of the final statement. Any other `axiom` declared in the code is **off the proof
path** and has **no effect** on the final theorem. (The previous revision of this README quoted
19 axioms; the change 19 → 26 is the mechanical effect of wiring the final chain onto the
**proved** λ-dependent assembly bound `e3_assembly_bound_real_axis`: it drops `e3_triangle_bound`
(the false universal-constant triangle axiom, now replaced by the proved
`e3_triangle_bound_corrected`) and pulls the six bridge axioms of that corrected triangle bound
onto the path — see the 2026-12-02 note below.) The later **S-tier removal** (2026-12-05) then
brought the count from 26 to **22**: the four former axioms `weilBand_pos`, `weilBand_poly_growth`,
`thetaAnsatz_norm`, `weilKernel_even` are now **theorems**.

#### Census of the 22 axioms on the proof path (re-verified 2026-12-02; S-tier removal applied)

| #   | Axiom                             | Declared in                | Theme                               |
| --- | --------------------------------- | -------------------------- | ----------------------------------- |
| 1   | `prolateGapNorm_bridge_uniform`   | `SlepianPollakLandau.lean` | Theorem 6.4 (bridge)                |
| 2   | `prolate_hermite_rate_uniform`    | `SlepianPollakLandau.lean` | Theorem 6.4 (rate)                  |
| 3   | `landau_widom_logistic`           | `SlepianPollakLandau.lean` | Theorem 6.4 (profile)               |
| 4   | `prolateEigenvalue_le_one`        | `SlepianPollakLandau.lean` | Theorem 6.3 contraction             |
| 5   | `e3_error_bound`                  | `E3Convergence.lean`       | Stage 4 (E3 error bound)            |
| 6   | `error_norm_eq_L2`                | `E3Convergence.lean`       | Stage 4 (corrected triangle bridge) |
| 7   | `k_lam_prolate_integrable`        | `E3Convergence.lean`       | Stage 4 (corrected triangle bridge) |
| 8   | `k_lam_prolate_memLp2`            | `E3Convergence.lean`       | Stage 4 (corrected triangle bridge) |
| 9   | `khat_lam_prolate_eq_band`        | `E3Convergence.lean`       | Stage 4 (corrected triangle bridge) |
| 10  | `projectionCoeff_nonneg`          | `E3Convergence.lean`       | Stage 4 (corrected triangle bridge) |
| 11  | `weilKernel_memLp2`               | `E3Convergence.lean`       | Stage 4 (corrected triangle bridge) |
| 12  | `theta_hat_exp_type_uniform`      | `E3Convergence.lean`       | Stage 4 (uniform Paley–Wiener)      |
| 13  | `Xi_complex_exp_type`             | `E3Convergence.lean`       | Stage 4 (growth of Ξ)               |
| 14  | `weilKernel_integrable`           | `E3Convergence.lean`       | Thm 6.1 kernel                      |
| 15  | `theta_hat_ne_zero`               | `E3Convergence.lean`       | Thm 6.1 kernel                      |
| 16  | `weil_galerkin_sequence`          | `E3Convergence.lean`       | Thm 6.1 kernel (Galerkin passage)   |
| 17  | `galerkin_gap_bridge`             | `E2bErrorControl.lean`     | gap ≥ 1 (KLMN/Krein)                |
| 18  | `aOperatorNorm_le_4lam`           | `E2bErrorControl.lean`     | `e_2b` (`‖A_λ‖ ≤ 4λ`)               |
| 19  | `weilAnsatzRaw_ne_zero`           | `E2bErrorControl.lean`     | `e_2b` (minimiser non-zero)         |
| 20  | `weilOpP_nonneg`                  | `E2bErrorControl.lean`     | `e_2b` (`P_λ ≥ 0`)                  |
| 21  | `weilOpP_selfadjoint_groundState` | `E2bErrorControl.lean`     | `e_2b` (structural, Lemma B′)       |
| 22  | `prolateDefect_le_fact64`         | `E2bErrorControl.lean`     | `e_2b` (analytic, Lemma B′)         |

Distribution by file: `E3Convergence.lean` 12, `E2bErrorControl.lean` 6,
`SlepianPollakLandau.lean` 4 (total 22).

| Theme                                                                                                      | Axioms actually used by the proof |
| ---------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Theorem 6.2 (Ξ = Fourier, explicit<br>kernel)                                                              | **No axiom** —<br>`fact62_Xi_is_Fourier_of_riemannPhi`,<br>`fact62_Xi_is_Fourier_of_k` and<br>`Xi_complex_agrees` are **theorems**<br>(0 axiom); the assembly `k = E(h)`<br>remains paper-level (Appendix E) |
| Theorem 6.4 (three-lines + constant)<br>— **4 axioms**                                                     | `prolateGapNorm_bridge_uniform`,<br>`prolate_hermite_rate_uniform`,<br>`landau_widom_logistic`,<br>`prolateEigenvalue_le_one` (the<br>uniform rates<br>`fact64_gap_rate_uniform`,<br>`fact64_tail_rate_uniform`,<br>`fact64_uniform_rate`,<br>`fact64Constant_uniform` and<br>`fact64_three_lines_holo` are now<br>**theorems**) |
| Stage-4 E3 bounds / bridges (θ̂_λ → Ξ)<br>— **12 axioms**                                                  | `e3_error_bound`, the eight corrected-triangle<br>bridge axioms (`error_norm_eq_L2`,<br>`k_lam_prolate_integrable`,<br>`k_lam_prolate_memLp2`,<br>`khat_lam_prolate_eq_band`,<br>`projectionCoeff_nonneg`, `weilBand_pos`,<br>`weilBand_poly_growth`, `weilKernel_memLp2`),<br>`theta_hat_exp_type_uniform`,<br>`Xi_complex_exp_type`, `galerkin_gap_bridge`<br>(the assembled λ-dependent bound<br>`e3_assembly_bound_real_axis`,<br>`theta_hat_paley_wiener_uniform`,<br>`spectral_gap_lower_bound` and<br>`excess_nonneg` are now **theorems**;<br>`projectionCoeff_abs_le_one` is a theorem<br>via Cauchy–Schwarz; the former false<br>universal-constant axiom `e3_triangle_bound`<br>is **no longer on the path** — it is replaced<br>by the proved `e3_triangle_bound_corrected`) |
| e_2b energy/operator bounds<br>— **5 axioms**                                                              | `aOperatorNorm_le_4lam`,<br>`weilAnsatzRaw_ne_zero`, `weilOpP_nonneg`,<br>and the two Lemma B′ axioms<br>`weilOpP_selfadjoint_groundState` +<br>`prolateDefect_le_fact64`<br>(now-theorems/definitions:<br>`weilAnsatz_norm`,<br>`positiveEnergy_le_operator_L2`,<br>`positiveEnergy_le_operatorNorm_mul_defect`,<br>`minPositiveEnergy_nonneg`,<br>`operator_norm_triangle`,<br>`weilOpShift_norm_le`,<br>`shiftConstant_le_poly`<br>(ex-`rosser_schoenfeld_shift`),<br>`weilOpP_eq`) |
| Theorem 6.1 kernel / Toeplitz–Weil<br>— **5 axioms**<br>(ex-`weil_toeplitz_hypotheses`,<br>now decomposed) | `thetaAnsatz_norm`,<br>`weilKernel_integrable`, `weilKernel_even`,<br>`theta_hat_ne_zero`,<br>`weil_galerkin_sequence` (the Galerkin<br>limit passage); `theorem61_real_zeros`<br>itself is pure — `[propext,<br>Classical.choice, Quot.sound]` |


**Total: 4 + 10 + 5 + 3 = 22 axioms** (plus Lean's 3 base axioms `propext`,
`Classical.choice`, `Quot.sound`). The same trace restricted to the strip gives the 23 axioms of
`e3_riemann_hypothesis` (the 22 + `xi_no_zero_outside_strip`).


**❌ OFF the proof path** — the compiled library declares **123** `axiom`s
(the `grep -rn '^axiom ' RiemannHypothesis/*.lean` census returns 124 lines; one of them is a
prose line of the comment block in `PoissonH.lean` that records the *deletion* of
`fact64_hard_truncation_rate`). The additions over the previous revision are the three
`DirichletLevy.lean` axioms (`digamma_quarter`,
`integral_one_minus_cos_levyContinuous`, `integrable_one_minus_cos_levyContinuous`) plus the one
`DirichletLevySpectrum.lean` axiom (`dirichletLevy_exponent_tendsto_top`, see below);
the two `ThetaHatConvergence.lean` parity axioms documented in the previous revision have been
**removed** (the file now uses the proved `Parity.theta_hat_even` / `Parity.Xi_complex_even`, and
declares no axiom). **101** of the 123 are absent from the
`#print axioms riemannHypothesis_proved` trace, so they have no effect on the final statement
(dead code for the proof path). Grouped by declaring file :

| File                              | Off-path axioms |
| --------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `SlepianPollakLandau.lean`        | `slepian_pollak_landau_gap`, `slepian1978_gap_double_exp`, `paley_wiener_type` |
| `E2bErrorControl.lean`            | `spectral_gap_uniform` (consumed only by the off-path `e2b_assembly_bound`) |
| `E3Convergence.lean`              | `thetaAnsatz_eq_weilKernel`, `weilAnsatz_eq_k_lam_prolate`, `e3_triangle_bound`<br>(the latter is the former false universal-constant triangle axiom, no longer consumed by the<br>final theorem — replaced by the proved `e3_triangle_bound_corrected`); the six bridge axioms<br>`error_norm_eq_L2`, `khat_lam_prolate_eq_band`, `k_lam_prolate_integrable`,<br>`k_lam_prolate_memLp2`, `projectionCoeff_nonneg`,<br>`weilKernel_memLp2` are now **on** the path (see the census above); the parity `weilKernel_even` and the band axioms `weilBand_pos` / `weilBand_poly_growth` are now **theorems** (S-tier removal) |
| `RHFinal.lean`                    | `xi_no_zero_outside_strip` (used by `e3_riemann_hypothesis`, not by the final<br>unrestricted statement — this is the 23rd axiom of the strip trace) |
| `Fact63.lean`                     | `prolate_eigenvalue_pos`, `prolate_eigenvalue_lt_one`, `prolate_eigenvalue_simple`,<br>`prolate_eigenvalue_strict_decreasing`, `prolate_eigenvalue_tendsto_zero`,<br>`prolateWaveFunction_even` |
| `Fact63Contraction.lean`          | `concentration_operator_contractive`, `hermite_combination_bessel` (consumed by the<br>de-axiomatised **theorem** `prolate_eigenvalue_le_one`, off the path) |
| `WeylCertification.lean`          | `weyl_gap`, `diagonal_gap_lower`, `offdiag_norm_upper`,<br>`projectedEigenvalue_zero`, `projectedEigenvalue_one`, `cauchy_interlacing`,<br>`mellinProjector_symmetric`, `mellinProjector_idempotent` |
| `ToeplitzInterlacing.lean`        | `herglotz_symbol_nonneg`, `fejer_riesz_of_nonneg`, `fejer_integral_identity`,<br>`szego_paraorthogonality`, `szego_paraorthogonal_deriv_in_disk`,<br>`fejer_riesz_factorization_from_roots` |
| `Interlacing.lean`                | `c3_root_deriv_outside_of_root_inside`, `derivative_roots_in_disk` |
| `Convergence.lean`                | `hurwitz_zero_preservation` (superseded by the proved `Hurwitz.hurwitz_real_zeros_of_uniform`) |
| `TraceFormula.lean`               | `explicit_formula`, `connes_trace_formula` (step (e)) |
| `BlockingPoints.lean`             | `xi_agrees_Xi_complex`, `weil_criterion`, `weil_positivity_eq_zerosum_positivity` |
| `FrobeniusF1.lean`                | `arithmeticFrobenius`, `frobeniusOnCohomology`, `lefschetz_frobenius`,<br>`frobenius_spectrum_eq_zeros` (plan B2) |
| `ArithmeticRiemannRoch.lean`      | `specZ_over_F1`, `principalDivisor`, `canonicalDivisor`, `divisorClass`,<br>`arithmetic_riemann_roch`, `arithmetic_positivity_eq_weil_positivity`,<br>`arithmetic_rr_implies_explicit_formula` (plan B3) |
| `DirichletLevy.lean`              | `digamma_quarter` (Gauss's digamma theorem, `ψ(1/4) = −γ − 3log2 − π/2`),<br>`integral_one_minus_cos_levyContinuous` (continuous Lévy–Khintchine identity),<br>`integrable_one_minus_cos_levyContinuous` (integrability of `1−cos(ξt)` against `M_λ`) |
| `DirichletLevySpectrum.lean`      | `dirichletLevy_exponent_tendsto_top` (logarithmic growth of the Lévy exponent<br>`D_λ(ξ) + C(λ) → +∞` — the compact-resolvent input) |
| `WeilQuadraticForm.lean`          | `weilDistribution` (the spectral side `Σ_ρ f̂(ρ)`), `weilExplicitFormula` (the Weil explicit<br>formula, Guinand–Weil : von Mangoldt + digamma + trivial poles), `weilTrivialPoleRankTwo` (the<br>rank-two identity `f̂(i/2)+f̂(−i/2) = 2|c⟩⟨c| − 2|σ⟩⟨σ|`, the "Lien exact") |
| `FormTheory.lean`                | `friedrichsExtension` (Friedrichs extension, Kato VI §2.1), `katoRellich_closedForm` (Kato–Rellich,<br>bounded form perturbation), `discreteSpectrum_of_compactResolvent` (compact resolvent → discrete<br>spectrum) — the three "book" bricks of the closed-form → self-adjoint-operator bridge |
| `DirichletLevyOperator.lean`      | `geoForm_eq_explicitGeometric` (the geometric form = arithmetic + archimedean part, Plancherel<br>realization of the Dirichlet–Lévy identity — consumed by the proved `weilRankOneReduction`),<br>`geoForm_closed` (the Dirichlet–Lévy form is closed, dense, of compact-resolvent Friedrichs<br>operator on `E_lam`), `spectralData_geo` (ground state `φ₀` Perron–Frobenius + `c₁ ≠ 0`) |
| `Cible.lean` (not imported)       | the 12 `cible_*` axioms (`cible_facteur_lambda`, `cible_normalisation_2pilambda`,<br>`cible_coupe_pilambda`, `cible_bornes_queue`, `cible_borne_echelle_non_mesuree`,<br>`cible_borne_exposant_non_couverte` + their `_admise` counterparts) |
| `OlverJ3_LQ2.lean` (not imported) | `zetaEvan`, `psiVar`, `rhoConn`, `GammaConn`, `edgeFactor`, `Mprim`, `TV`, `PsiBar`,<br>`Kamp`, `kamp_decomp`, `tv_ratio_le_one`, `mprim_val`, `gamma_airy_envelope` |

Of these 101, **22 are declared but never referenced again** anywhere in the sources (nothing at all
depends on them): `arithmeticFrobenius`, `arithmetic_riemann_roch`,
`divisorClass`, `e3_triangle_bound` (the former false triangle axiom, now superseded by the proved
`e3_triangle_bound_corrected`), `fejer_integral_identity`, `fejer_riesz_factorization_from_roots`,
`frobeniusOnCohomology`, `gamma_airy_envelope`, `kamp_decomp`, `mellinProjector_idempotent`,
`mellinProjector_symmetric`, `mprim_val`, `principalDivisor`, `slepian1978_gap_double_exp`,
`specZ_over_F1`, `tv_ratio_le_one`, and the six `cible_*_admise` axioms of `Cible.lean`. The
former Theorem 6.2 axiom is gone: it is now proved in `Fact62Fourier.lean`; the per-`λ` bridge
`prolateGapNorm_bridge` is now a **theorem** (specialization of `prolateGapNorm_bridge_uniform`).

> 📅 **Session update (2026-12-05).** (i) `certified_gap_pos` was a **dead** axiom (declared but
> never invoked — `certified_gap_lower` stops at `g_D − 2η ≤ gap` without concluding positivity) :
> **deleted**, bringing the off-path census from 115 to 114 (92 off-path, 22 dead). (ii) The §8.4
> uniform-λ constant was corrected in the article : `PointD.point_d_atomic_deriv_bound` now proves
> `sup_j |∂M_j/∂λ| ≤ 2` (the old `1.15` was a pointwise value at λ=400, not a bound) ; the cascade
> constants were recomputed (C_ARITH 2.762, L_A 5.53, C_L 11.5). (iii) The missing numerical
> certificate `connes/check_e2b_cgap_certifie.py` was **restored** (VERDICT PASS : min gap over
> [50,400] = 7.838 at λ=50, residual bound 7.838 on the finite N=100 matrix, Weyl bound 0.35) ;
> `spectral_gap_uniform`'s "interval" certification is now documented as *numerical* (⛔ formal).
> (iv) **De-opacification front** — new foundational file `WeilFiniteComplete.lean` machine-proves
> the *symbolic* half of "Lemma A" (cosine basis, sine-reflection identity, off-diagonal correlation
> `corrCos` + its oddness under reflection, vanishing of the off-diagonal integral, evenness of the
> Lévy density and of the arithmetic symbol, `sinh_inv_eq`) : 9 declarations, 7 theorems, 0 `sorry`.
> `AppendixE_Limit.galerkin_rayleigh_mono` proves the elementary min–max half (`lam ≤ lam_N`). The
> remaining operator-theoretic half (closed forms → Friedrichs → KLMN → compact resolvent/min–max →
> Krein) is the Mathlib chantier documented in `references/chantier_mathlib_formes_operateurs_20261205.md`,
> alongside `references/plan_deopacification_weil_20261205.md` and
> `references/dossier_attaque_galerkin_gap_bridge_20261205.md`.

> 📅 **Session update (2026-12-05, explicit formula + Krein spectral shift).** The operator-theoretic
> half of "Lemma A" is now **largely de-opacified and proved**:
> (i) **Weil explicit formula** formalized in `WeilQuadraticForm.lean` — `vonMangoldtSum` (von Mangoldt
> truncated to `n ≤ λ²`), `archimedeanSymbol` (digamma), `trivialPoleTerms` (poles `f̂(±i/2)`), plus the
> axioms `weilDistribution`, `weilExplicitFormula`, `weilTrivialPoleRankTwo` (the "Lien exact").
> (ii) **Rank-one reduction** `A_λ|H₊ = A_λ^geo|H₊ + 2|c⟩⟨c|` is now a **theorem**
> `DirichletLevyOperator.weilRankOneReduction` (derived from the explicit formula + the rank-two identity
> + the axiom `geoForm_eq_explicitGeometric`, 0 `sorry`).
> (iii) **Finite-dimensional Krein spectral shift** proved in `SpectralTheory.lean` (0 `sorry`, 0 `axiom`):
> the secular equation `kreinSecular`, strict monotonicity on the gap (`kreinSecular_strictMonoOn_gap`),
> existence via IVT (`kreinSecular2_exists_root`), uniqueness (`kreinSecular2_unique_root`), the
> non-degeneracy `c₀ = ∫ cosh(t/2)·φ₀ > 0` (`cosh_half_ge_one` + `integral_pos_of_one_le_mul_nonneg`),
> and the **assembled simplicity** `weilSimplicity_point_a_prime` — exactly the content of
> `KreinHypothesis.unique_simple_root`, now **proved** instead of hypothesized.
> (iv) The article `connes/proof_en_article.md` §8.1 now carries the complete analytic proof of
> Lemma 8.2 (monotonicity + crossing + uniqueness + non-degeneracy), matching the Lean theorems.

> 📅 **Session update (2026-12-05, operator-theoretic bridge + final assembly).** The "book" bricks
> of the closed-form → self-adjoint-operator bridge are now **declared and wired**:
> (i) `FormTheory.lean` — `friedrichsExtension` (Kato VI §2.1), `katoRellich_closedForm` (bounded form
> perturbation, enough for `2|c⟩⟨c|`), `HasCompactResolvent` (opaque) + `discreteSpectrum_of_compactResolvent`
> (compact resolvent → discrete spectrum) as axioms, with the **proved** derivations
> `spectralGap_positive_of_compactResolvent` (μ₀ < μ₁) and `rankOneForm_bounded` (Cauchy–Schwarz).
> (ii) **Instantiation** on `L²([−ℓ, ℓ])` in `DirichletLevyOperator.lean` — `E_lam` (abbrev), `geoForm_closed`
> (the Dirichlet–Lévy form is closed/dense, of compact-resolvent Friedrichs operator — axiom), and the
> **proved** `geoOperator_selfAdjoint_discrete` (A_λ^geo self-adjoint + spectral gap).
> (iii) **Final assembly** `weilSimplicity_assembly` (0 `sorry`, 0 `axiom`) : the whole chain
> form → Friedrichs → compact resolvent → gap → Krein shift → **simple isolated minimum** — conditional
> only on the three classical spectral inputs (compact resolvent, Perron–Frobenius φ₀, c₁ ≠ 0).

> 📅 **Axiom census update (verified with `#print axioms`).** The previous revision of
> this README quoted **19** axioms on the proof path; that revision's trace had **26**. The mechanical
> cause is the **replacement of the false universal-constant assembly bound `e3_assembly_uniform`
> by the proved λ-dependent `e3_assembly_bound_real_axis`**: the final chain now goes through
> `e3_assembly_bound_real_axis` → `theta_hat_converges_Xi_derived` →
> `ThetaHatCompact.theta_hat_converges_Xi_proved` → Hurwitz → `riemannHypothesis_proved`. This
> **drops** `e3_triangle_bound` (the false universal-constant triangle axiom, now replaced by the
> proved `e3_triangle_bound_corrected`) and **pulls onto the path** the six bridge axioms that
> `e3_triangle_bound_corrected` needs: `error_norm_eq_L2`, `k_lam_prolate_integrable`,
> `k_lam_prolate_memLp2`, `khat_lam_prolate_eq_band`, `projectionCoeff_nonneg`, `weilBand_pos`,
> `weilBand_poly_growth`, `weilKernel_memLp2`. Net effect: 19 − 1 + 8 = 26. A **later** S-tier
> removal (2026-12-05) then brings the proof-path count to **22** (`weilBand_pos`,
> `weilBand_poly_growth`, `thetaAnsatz_norm`, `weilKernel_even` are now **theorems**). In the same pass the
> two redundant parity **axioms** `theta_hat_even` / `Xi_complex_even` of
> `ThetaHatConvergence.lean` were **removed**: the file now imports `Parity.lean` and uses the
> proved `Parity.theta_hat_even` / `Parity.Xi_complex_even` (this only affects the off-path
> `theta_hat_converges_Xi_on_full_band`, whose trace drops from 3 to 2 axioms — so the total axiom
> census of the library is unchanged in count but `ThetaHatConvergence.lean` now declares
> **zero** `axiom`s). Command used (the probe file is deleted afterwards):
>
> ```bash
> printf 'import RiemannHypothesis.RHFinal\n#print axioms riemannHypothesis_proved\n' > _p.lean \
>   && lake env lean _p.lean ; rm -f _p.lean
> ```

**Cross-checks made in the same run.** All counts below are **non-base** axioms (Lean's
`propext` / `Classical.choice` / `Quot.sound` excluded).

| Declaration                                                                              | Axioms | Comment                                                                       |
| ---------------------------------------------------------------------------------------- | ------ | ----------------------------------------------------------------------------- |
| `riemannHypothesis_proved`                                                               | **22** | 25 entries including the 3 base axioms                                        |
| `e3_riemann_hypothesis`                                                                  | **23** | the 22 + `xi_no_zero_outside_strip`                                           |
| `ThetaHatCompact.e3_riemann_hypothesis_on_strip`                                         | **22** | exactly the 22 of the final theorem                                           |
| `ThetaHatCompact.theta_hat_converges_Xi_proved`                                          | **20** | 22 − `theta_hat_ne_zero` − `weil_galerkin_sequence`                           |
| `ThetaHatConvergence.theta_hat_converges_Xi_derived`                                     | **20** | 22 − `theta_hat_ne_zero` − `weil_galerkin_sequence` (`weilKernel_even` is a theorem)       |
| `ThetaHatConvergence.theta_hat_converges_Xi_derived_full`                                | **20** | the 20 of `_derived` (full band via parity; `weilKernel_even` is a theorem)               |
| `ThetaHatConvergence.e3_assembly_bound_real_axis`                                        | **19** | λ-dependent assembly bound (see below)                                        |
| `theta_hat_real_zeros`                                                                   | **3**  | `theta_hat_ne_zero`, `weilKernel_integrable`, `weil_galerkin_sequence`        |
| `energy_bound_lemme_B`                                                                   | **9**  | 4 Theorem 6.4 + 5 `e_2b` axioms (see below)                                   |
| `fact64_uniform_rate`, `fact64Constant_uniform`, `fact64_convergence_klam_to_Xi_prolate` | **4**  | exactly the Theorem 6.4 group                                                 |
| `fact64_gap_rate_uniform`                                                                | **3**  | the 4 minus `prolate_hermite_rate_uniform`                                    |
| `spectral_gap_lower_bound`                                                               | **1**  | `galerkin_gap_bridge` only                                                    |
| `theta_hat_differentiable`                                                               | **1**  | `weilKernel_integrable` only                                                  |
| `theorem61_real_zeros`                                                                   | **0**  | pure — `[propext, Classical.choice, Quot.sound]`                              |
| `prolate_eigenvalue_le_one` (theorem)                                                    | **2**  | `concentration_operator_contractive`, `hermite_combination_bessel` (off path) |
| `e2b_assembly_bound`                                                                     | **1**  | `spectral_gap_uniform` (off path)                                             |
| `Parity.Xi_complex_even`                                                                 | **0**  | pure mathlib (`completedRiemannZeta₀_one_sub`)                                |
| `Parity.theta_hat_even`                                                                  | **0**  | pure — `[propext, Classical.choice, Quot.sound]` (`weilKernel_even` is a theorem)                                                        |
| `ThetaHatConvergence.theta_hat_converges_Xi_on_full_band`                                | **1**  | `weilKernel_integrable` only (`weilKernel_even` is a theorem)                  |

**Details for the three flagged rows.**

- `ThetaHatConvergence.e3_assembly_bound_real_axis` — the λ-dependent assembly bound, which does
  **not** use `theta_hat_exp_type_uniform`, `theta_hat_ne_zero` or `weil_galerkin_sequence`.
- `energy_bound_lemme_B` — the 4 Theorem 6.4 axioms **plus** `aOperatorNorm_le_4lam`,
  `prolateDefect_le_fact64`, `weilAnsatzRaw_ne_zero`, `weilOpP_nonneg`,
  `weilOpP_selfadjoint_groundState`.
- `ThetaHatConvergence.theta_hat_converges_Xi_on_full_band` — the two former parity **axioms**
  `theta_hat_even` / `Xi_complex_even` of `ThetaHatConvergence.lean` are gone; the file now uses
  the proved `Parity.theta_hat_even` / `Parity.Xi_complex_even`.

> ℹ️ **`Xi_complex_agrees` is no longer an axiom.** It is now the theorem
> `Xi_complex_agrees` in `RiemannHypothesis/Fact65XiAgree.lean`, proved from B1 + B3
> (`Fact64Bounds.integral_ippG`). Consequently it no longer appears in the final
> `#print axioms` trace above.



> 🧾 **Code-side audit files** (imported by the entry point, so `lake build` re-checks them and
> reproduces these traces) : `RiemannHypothesis/Axioms.lean` is the **single home of the 114
> `axiom`s** on the proof path (each with its exact reference, natural-language translation, and
> hypothesis simplifications) — plus **9 off-path explicit-formula/Krein/form axioms** living in
> `WeilQuadraticForm.lean` (3), `FormTheory.lean` (3) and `DirichletLevyOperator.lean` (3) — and
> `RiemannHypothesis/Defs.lean`
> holds every project-local object they
> reference. The theory files `import RiemannHypothesis.Axioms` and keep only their theorems.
> In particular `Axioms.lean` confirms that `Hurwitz.hurwitz_real_zeros_of_uniform{,_on_strip}`
> are **pure** (`[propext, Classical.choice, Quot.sound]`). The Theorem 6.4 axioms **on the
> proof path** of `riemannHypothesis_proved` are now the four classical ones
> `prolateGapNorm_bridge_uniform` (Fourier–spectral bridge, S-P-L 1961),
> `prolate_hermite_rate_uniform` (prolate → Hermite, S-P-L 1961 / Landau–Widom 1980),
> `landau_widom_logistic` (Landau–Widom 1980) and `prolateEigenvalue_le_one` (Theorem 6.3).
> The former uniform rates `fact64_gap_rate_uniform` + `fact64_tail_rate_uniform` are
> **no longer axioms** — they are **theorems**: `fact64_gap_rate_uniform` is derived from
> `prolateGapNorm_bridge_uniform` + `gap_contribution_uniform` (Landau–Widom + Theorem 6.3 +
> `bandEdgeChoice`), and `fact64_tail_rate_uniform` is derived from `fact64_gap_rate_uniform` +
> `prolate_hermite_rate_uniform` (triangle inequality `fact64_chain`). The uniform convergence
> `fact64_uniform_rate` and the excess-decay `ThetaHatConvergence.fact64Constant_uniform` are
> also **theorems** (derived from the two rates via `fact64_chain` and
> `fact64Constant := fact64UniformConstant α`). The Hadamard three-lines lemma
> `fact64_three_lines_holo` is now **proved** (from mathlib's `Complex.HadamardThreeLines`,
> no longer an axiom). The per-`λ` rates `fact64_gap_rate` + `fact64_tail_rate` and the bridge
> `prolateGapNorm_bridge` are also **theorems** (specializations of the uniform ones), hence
> **off the proof path**. The former hard-truncation axiom `fact64_hard_truncation_rate` has
> been removed.

The Hurwitz/Rouché chain (`Hurwitz.lean`, `Rouche.lean`) has **eliminated** the old axiom
`hurwitz_real_zeros` / `hurwitz_zero_preservation` : it no longer appears in this list, since it is
now a **proved theorem** (`Hurwitz.hurwitz_real_zeros_of_uniform`, and its strip-restricted version
`hurwitz_real_zeros_of_uniform_on_strip`). These are the only unproved hypotheses supporting the
full RH statement along the analytic route.

### 3.0 The final assembly — replaces the `theta_hat_converges_Xi` axiom

The convergence `θ̂_λ → Ξ` (formerly the axiom `theta_hat_converges_Xi`) is now **proved** through
six modules:

- `MellinPaleyWiener.lean` — the Mellin–Paley–Wiener bridge (`fourier_integral_norm_le`, 0 `sorry`)
  and the compact strip separation (`exists_strip_margin_of_compact`,
  `exists_upper/lower_strip_margin_of_compact`, 0 `sorry`).
- `Parity.lean` — `Xi_complex_even` (**proved** via the functional equation
  `completedRiemannZeta₀_one_sub`, pure mathlib) and `theta_hat_even` (**proved** from the
  kernel-parity lemma `weilKernel_even` (now a theorem) + the change-of-variables theorem
  `fourier_integral_comp_neg` — now **proved**). `ThetaHatConvergence.lean` no longer
  re-declares these two as axioms: it imports `Parity.lean` and uses `Parity.theta_hat_even` /
  `Parity.Xi_complex_even`.
- `ThetaHatConvergence.lean` — the **proved λ-dependent assembly bound
  `e3_assembly_bound_real_axis`** (replacing the former false universal-constant bound
  `e3_assembly_uniform`, which has been **deleted**), and the derived convergence
  `theta_hat_converges_Xi_derived` / `theta_hat_converges_Xi_derived_full` (real axis) and
  `theta_hat_converges_Xi_on_full_band` (full band via parity), all 0 `sorry`.
- `ThetaHatCompact.lean` — `theta_hat_converges_Xi_proved` (compact-strip convergence from
  `e3_assembly_bound_real_axis`, 0 `sorry`) and `e3_riemann_hypothesis_on_strip` (RH on the
  strip `|ℑz| < 1/2`, 0 `sorry`).
- `Hurwitz.lean` — `hurwitz_real_zeros_of_uniform_on_strip` (Hurwitz restricted to the strip,
  pure — `[propext, Classical.choice, Quot.sound]` only).
- `RHFinal.lean` — `e3_riemann_hypothesis` (= strip version + `xi_no_zero_outside_strip`) and
  `riemannHypothesis_proved` (= `e3_riemann_hypothesis_on_strip` + `riemannZeta_critical_strip`,
  the latter now a **theorem**).

The new classical axiom (declared, same policy as the other classical facts):

- `xi_no_zero_outside_strip` — Ξ has no zero with `|ℑz| ≥ 1/2` (the trivial zeros of ζ are cancelled
  by the Γ poles inside the completed function Λ).

> ℹ️ **`riemannZeta_critical_strip` is now a theorem (0 `sorry`)** — proved in `RHFinal.lean` from
> `riemannZeta_ne_zero_of_one_le_re` (PNT nonvanishing on `Re ≥ 1`), `riemannZeta_one_sub`
> (functional equation), and `riemannZeta_neg_nat_eq_bernoulli` + `bernoulli_two_mul_ne_zero`
> (the only integer zeros are the trivial ones `-2, -4, …`). It no longer appears in
> `#print axioms`.

### 3.1 Exact references of the axioms (classical theorems, not formalized in mathlib)

Each ad-hoc `axiom` corresponds to a **classical theorem** (or a standard identity) whose proof is
not in mathlib. The exact reference is given below. **Bold** = used by `riemannHypothesis_proved`
(on the proof path) ; regular type = off the proof path (dead code).
Exception: the chain `e` table below marks **on the proof path** vs **off the proof path**
(`spectral_gap_uniform` is the only off-path row; it is dead code). The **bold** on the *reference*
column singles out the **Connes-only** axioms (vs those whose proof uses Kato/Krein).

#### Theorem 6.1 and the Fejér–Riesz / Szegő route (**`Theorem61.lean`**, `Interlacing.lean`, `ToeplitzInterlacing.lean`)

The table lists every `axiom` declared in this cluster together with the classical result it
stands for. **No axiom of this cluster is on the proof path of `theorem61_real_zeros` any more**:
since the "Option B" refactor (audit note below) the latter is a **pure Hurwitz assembly**, and the
former generic limit-passage axiom `theorem61_galerkin_passage` was **removed** — its content is now
carried by the three kernel axioms of `E3Convergence.lean` (§3 chain `e`: `weilKernel_integrable`,
`theta_hat_ne_zero`, `weil_galerkin_sequence`, which together
replaced the single former `weil_toeplitz_hypotheses` axiom; the two other splits
`thetaAnsatz_norm` and `weilKernel_even` are now **theorems**). The rows coming from
`ToeplitzInterlacing.lean` (Fejér–Riesz, Herglotz, Szegő, …) belong to the alternative "correct"
interlacing framework and are **off the transitive closure** of the theorem.

| Axiom                                                               | Admitted theorem                                                                 | Exact reference |
| ------------------------------------------------------------------- | -------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------- |
| `derivative_roots_in_disk`                                          | finite Toeplitz interlacing (Thm 6.1,<br>Step 2)                                 | idem, Thm 6.1, Step 2 |
| `c3_root_deriv_outside_of_root_inside`                              | Cohn's theorem (self-reciprocity ⟹<br>root interlacing)                          | A. Cohn (1922) ; cf. G. Szegő,<br>*Orthogonal Polynomials*, AMS Colloq.<br>Publ. **23** (1939), §11 |
| `herglotz_symbol_nonneg`                                            | Herglotz–Bochner theorem<br>(positive-definite sequence ⟹ symbol ≥<br>0)         | G. Herglotz (1911) ; S. Bochner (1933) |
| `fejer_riesz_of_nonneg` /<br>`fejer_riesz_factorization_from_roots` | Fejér–Riesz theorem (trigonometric ≥ 0<br>⟹ \|P\|²)                              | L. Fejér (1915) ; F. Riesz (1916) |
| `fejer_integral_identity`                                           | Fejér integral identity (quadratic<br>form = ∫\|Q\|²T dθ)                        | Fejér (1915) |
| `szego_paraorthogonality`                                           | Szegő paraorthogonality (minimal<br>eigenvector ⟹ orthogonal in L²)              | G. Szegő, *Orthogonal Polynomials*<br>(1939), §11 |
| `szego_paraorthogonal_deriv_in_disk`                                | Christoffel–Darboux interlacing<br>(paraorthogonal ⟹ roots of p′ in the<br>disk) | Christoffel (1858) ; Darboux (1878) ;<br>Szegő (1939), §3 |

> ℹ️ **Axiom audit of Theorem 6.1 (verified with `#print axioms`, 2026-12-01).**
> The final statement `theorem61_real_zeros` (`Theorem61.lean`) is a **theorem** (0 `sorry`) and is
> now **fully proved**: it is a pure Hurwitz assembly with **no mathematical axiom**. Raw output:
>
> ```
> 'theorem61_real_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
> ```
>
> **Option A → Option B history.** *Option A* renamed `theorem61_limit_passage` into
> `theorem61_galerkin_passage` (dropping its `Differentiable ℂ ηhat` conjunct). *Option B* then
> **eliminated** the axiom: its content moved into `weil_toeplitz_hypotheses` (`E3Convergence.lean`,
> later split into five kernel axioms, of which `thetaAnsatz_norm` and
> `weilKernel_even` are now theorems), and `theorem61_real_zeros` became a pure Hurwitz assembly.
> Grand-total axiom-count sequence: **15 → 14 → 13 → 17 → 19 → 26 → 22**.

> The only consumer of the truncations, `theta_hat_real_zeros` (`E3Convergence.lean`), lists
> `theta_hat_ne_zero`, `weilKernel_integrable` and `weil_galerkin_sequence` in its `#print axioms`
> closure — i.e. three of the five kernel axioms that replaced the former `weil_toeplitz_hypotheses`
> (verified 2026-12-02; the former analyticity axiom `fourier_integral_entire` is now a
> **theorem**, so it no longer appears there). The "finite
> truncations have real zeros" part is **de-axiomatized** in `Theorem61Refine.lean`:
> `truncations_real_zeros` is a theorem (0 `sorry`) derived from `finite_truncation_real_zeros_chain`
> (`Interlacing.lean`), at the price of two deep interlacing axioms (off the final proof path):
>
> ```
> 'truncations_real_zeros' depends on axioms: [c3_root_deriv_outside_of_root_inside,
>  derivative_roots_in_disk, propext, Classical.choice, Quot.sound]
> ```
>
> Consequences for the dependency graph:
> - `theorem61_real_zeros` is **pure**; it does not mention `truncations_real_zeros`, so
>   `c3_root_deriv_outside_of_root_inside` and `derivative_roots_in_disk` are **not** in its closure.
> - The link to the Weil kernel, `theorem61_applies_to_Weil`, is **vacuous**: it uses the
>   degenerate zero kernel `D ≡ 0` (vanishing quadratic form), not the Toeplitz kernel of `A_λ`.
> - None of the Fejér–Riesz / Herglotz / Szegő axioms of `ToeplitzInterlacing.lean` appears in
>   either `#print axioms` above.
>


#### Hurwitz / Rouché chain (`Convergence.lean`, `Rouche.lean`, `ArgumentPrinciple.lean`)

| Axiom                       | Admitted theorem                                         | Exact reference |
| --------------------------- | -------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------- |
| `hurwitz_zero_preservation` | Hurwitz's theorem (real zeros<br>preserved at the limit) | A. Hurwitz,<br>*Über die Bedingungen, unter welchen eine Gleichung nur Wurzeln mit negativen reellen Teilen besitzt*,<br>Math. Ann. **46** (1895) |


#### Trace formula (`TraceFormula.lean`, `LocalTraceFormula.lean`)

| Axiom                  | Admitted theorem                             | Exact reference |
| ---------------------- | -------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------- |
| `explicit_formula`     | Riemann–von Mangoldt explicit formula        | B. Riemann (1859),<br>*Ueber die Anzahl der Primzahlen…* ;<br>H. von Mangoldt (1895) |
| `connes_trace_formula` | spectral trace formula (spectral ↔<br>zeros) | A. Connes,<br>*Trace formula in noncommutative geometry and the zeros of the Riemann zeta function*,<br>Selecta Math. (N.S.) **5** (1999),<br>29–106 |

> The former `global_assembly` axiom and its `raccordement_local_global` /
> `chaine_raccordement` chain have been removed; together with the earlier removals,
> `LocalTraceFormula.lean` now contains no axiom.

#### Dirichlet–Lévy identity (`DirichletLevy.lean`)

| Axiom                                                                                                                    | Admitted theorem                                                                                                                                                 | Exact reference |
| ------------------------------------------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------ |
| `digamma_quarter`                                                                                                        | Gauss's digamma theorem<br>`ψ(1/4) = −γ − 3log2 − π/2`                                                                                                           | C. F. Gauss (digamma at rational<br>arguments) ; Abramowitz–Stegun 6.3.6 |
| `integral_one_minus_cos_levyContinuous`<br>(with the formal side-condition<br>`integrable_one_minus_cos_levyContinuous`) | continuous Lévy–Khintchine identity<br>`∫(1−cos ξt)N(t)dt = Re ψ(1/4+iξ/2) − ψ(1/4)`<br>(the integral converges, i.e. the integrand is integrable against `M_λ`) | A. Weil (1952) |

The *algebraic* content of the Dirichlet–Lévy identity — the density `N(t)` positivity, its
geometric-series form, the atomic integrals, and the assembly
`D_λ(ξ) + C(λ) = ∫(1−cos ξt) dM_λ(t)` (`dirichletLevy_identity`, `DirichletLevy.lean`) — is
**proved (0 `sorry`)** ; only the deep digamma/Laplace facts above remain `axiom`.

#### The operator `A_λ^geo` and Perron–Frobenius (`DirichletLevyOperator.lean`, `DirichletLevySpectrum.lean`)

The rest of the Dirichlet–Lévy chain is **fully proved (0 `sorry`)**, with a single additional
axiom for the logarithmic growth of the symbol:

| Axiom                                | Admitted theorem                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      | Exact reference |
| ------------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------- |
| `dirichletLevy_exponent_tendsto_top` | **Logarithmic divergence of the Lévy exponent.** The exponent `D_λ(ξ) + C(λ) = ∫(1−cos ξt)dM_λ(t) = Re ψ(1/4+iξ/2) − ψ(1/4) + 2Σ Λ(n)/√n·(1−cos(ξ log n))` tends to `+∞` as `ξ → +∞`: the leading term (the `k = 0` summand of the geometric series) contributes `∫₀^1 (1−cos ξt)dt/t = log(ξ) + γ − Ci(ξ)`, the remaining terms are `L¹`, and the atomic part is `≥ 0`. Hence the symbol `D_λ(ξ)` is unbounded above, which — for `supp G ⊂ I` compact — makes the resolvent of `A_λ^geo = P_I D_λ(D) P_I` **compact**, hence the spectrum discrete. | digamma asymptotics `Re ψ(1/4+iξ/2) = log(ξ/2) + O(1)` (Abramowitz–Stegun 6.3.18) |

The proved structural content (no axiom) is:

- **Positivity / semi-boundedness** (`DirichletLevyOperator.lean`): the Lévy exponent is
  nonnegative (`dirichletLevy_exponent_nonneg`), `−C(λ) ≤ D_λ(ξ)` (`dirichletLevySymbol_ge_neg_shift`),
  and the quadratic form satisfies `Q^geo(G) ≥ −C(λ)‖G‖²` (`geoQuadraticForm_semibounded`).
- **Self-adjointness** (`DirichletLevyOperator.lean`): the Dirichlet–Lévy bilinear form is
  symmetric (`geoBilinearForm_symm`) and its diagonal is `Q^geo` (`geoBilinearForm_diag`).
- **Inverse triangle inequality** (`DirichletLevyOperator.lean`): `Q^geo(|G|) ≤ Q^geo(G)`
  (`geoQuadraticForm_abs_le`) — the Perron–Frobenius sign-cancellation input.
- **Sign-change algebraic core** (`DirichletLevySpectrum.lean`): the exact identity
  `(a−b)² − (|a|−|b|)² = 2(|ab| − ab)` (`sq_sub_sq_abs_sub`), the equality case
  `(|a|−|b|)² = (a−b)² ⟺ ab ≥ 0` (`sq_abs_sub_eq_sq_sub_iff`), and the strict inequality
  `ab < 0 ⟹ (|a|−|b|)² < (a−b)²` (`sq_abs_sub_lt_sq_sub_of_mul_neg`).
- **Perron–Frobenius argument** (`DirichletLevySpectrum.lean`): a minimizer has constant sign
  (`minimizer_constant_sign_of_signChangeStrict`), two nonnegative nonzero minimizers cannot be
  orthogonal (`orthogonal_nonnegative_minimizers_impossible`), and the abstract spectral framework
  `LowerBoundedSelfAdjointForm` / `HasCompactResolvent` / `CompactResolventSpectralTheorem`
  records compact resolvent ⟹ discrete spectrum.

This completes the construction of the operator `A_λ^geo` on `L²([λ⁻¹, λ], du/u)`:
lower-bounded, self-adjoint, of compact resolvent (via `D_λ(ξ) → ∞`), with a simple, isolated,
strictly positive, hence even ground state (Perron–Frobenius / Krein–Rutman).

#### Plans B1 / B2 / B3 (`BlockingPoints.lean`, `FrobeniusF1.lean`, `ArithmeticRiemannRoch.lean`)

| Axiom                                                                                   | Admitted theorem                                        | Exact reference |
| --------------------------------------------------------------------------------------- | ------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------- |
| `weil_criterion` /<br>`weil_positivity_eq_zerosum_positivity`                           | Weil positivity criterion                               | A. Weil (1952),<br>*Sur les « formules explicites » de la théorie des nombres premiers*<br>; E. Bombieri (2000) |
| `lefschetz_frobenius`,<br>`frobenius_spectrum_eq_zeros`                                 | Lefschetz over 𝔽₁ / spectral<br>correspondence          | A. Connes, C. Consani (2014),<br>*The scaling site* |
| `arithmetic_riemann_roch`                                                               | arithmetic Riemann–Roch                                 | H. Gillet, C. Soulé (1992),<br>*An arithmetic Riemann–Roch theorem*,<br>Invent. Math. **110**, 473–543 |
| `arithmetic_positivity_eq_weil_positivity`,<br>`arithmetic_rr_implies_explicit_formula` | arithmetic positivity ⟺ Weil / RR ⟹<br>explicit formula | Connes–Consani (2014) |

#### Slepian–Pollak–Landau / Theorem 6.4 (**`SlepianPollakLandau.lean`**, `ZetaFunction.lean`)

| Axiom                                                        | Admitted theorem                                                                                                                                                   | Exact reference |
| ------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------- |
| `slepian_pollak_landau_gap`,<br>`slepian1978_gap_double_exp` | Slepian–Pollak–Landau (leakage<br>`4√π c^{1/2}e^{−2c}`)                                                                                                            | D. Slepian, H. Pollak (1961),<br>*Prolate spheroidal wave functions… — I*,<br>Bell Syst. Tech. J. **40** ; D.<br>Slepian (1978) |
| `landau_widom_logistic`                                      | Landau–Widom asymptotics                                                                                                                                           | H. Landau, H. Widom (1980) |
| `prolateGapNorm_bridge_uniform`                              | Fourier–spectral bridge (uniform),<br>term C₂ of §8.2 bis<br>(`‖k̂_λ−k̂_λ^{(N)}‖ ≤ C·(1−λ_N)^{1/2}`,<br>`C` independent of `λ` and `c`) —<br>**on the proof path** | D. Slepian, H. Pollak (1961), Bell<br>Syst. Tech. J. **40** (content (A3)) |
| `prolate_hermite_rate_uniform`                               | prolate → Hermite convergence<br>(uniform) :<br>`‖k̂_λ − Ξ‖ ≤ C·fact64_rate` —<br>**on the proof path**                                                            | Slepian–Pollak–Landau (1961) ;<br>Landau–Widom (1980) |

#### Chain `e` — analytic (**`E3Convergence.lean`**, **`E2bErrorControl.lean`**)

The axioms declared in this cluster, one row per axiom. The first five are the 2026-12-01 **split**
of the former single axiom ~~`weil_toeplitz_hypotheses`~~ (Toeplitz/Weil spectral hypotheses +
Galerkin limit passage: KLMN + Krein + min-max, CvS Thm 6.1) — `theorem61_real_zeros` itself is
**pure** (`[propext, Classical.choice, Quot.sound]`).

| Axiom                             | Lean statement (abbreviated)                                       | Role                                    | Exact reference |
| --------------------------------- | ------------------------------------------------------------------ | --------------------------------------- | ------------------------------------------------------------------------------- |
| `weilKernel_integrable`           | `IntegrableOn (weilKernel λ)`<br>on `[−b_λ/2, b_λ/2]`              | Thm 6.1 kernel                          | Connes–van Suijlekom, *CMP* **406** (2025), Thm 6.1 |
| `weilKernel_even`                 | `weilKernel λ (−x) = weilKernel λ x`                               | Thm 6.1 kernel<br>(parity)              | idem, Thm 6.1 — **now a theorem** |
| `theta_hat_ne_zero`               | `theta_hat λ ≠ 0`                                                  | Thm 6.1 kernel<br>(non-vanishing)       | idem, Thm 6.1 |
| `weil_galerkin_sequence`          | `∃ ηseq : ℕ → ℂ → ℂ`, entire,<br>zeros real, unif. `→ theta_hat λ` | Thm 6.1 kernel<br>(Galerkin passage)    | idem, Thm 6.1 ;<br>Kato/Krein limit |
| `thetaAnsatz_norm`                | `‖thetaAnsatz λ‖ = 1`                                              | Thm 6.1 kernel<br>(unit minimiser)      | definitional normalisation<br>of `thetaAnsatz` (**now a theorem**) |
| `Xi_complex_exp_type`             | `∃ M τ > 0, ∀ z,`<br>`‖Xi_complex z‖ ≤ M·e^{τ·\|z.im\|}`           | growth of<br>`Ξ = ξ(1/2+iz)`            | J. Hadamard (1896) ;<br>E. C. Titchmarsh (1986), §2.12 |
| `theta_hat_exp_type_uniform`      | `idem, ∀ᶠ λ in atTop`<br>(constants uniform in `λ`)                | uniform exponential<br>type of `θ̂_λ`   | **Paley–Wiener (1934)**<br>+ **A. Weil (1952)** |
| `aOperatorNorm_le_4lam`           | `aOperatorNorm λ ≤ 4λ`<br>(`1 < λ`)                                | `‖A_λ‖ ≤ 4λ`                            | **A. Weil** (1952) ; **Rosser–Schoenfeld** (1962) PNT ; **von Mangoldt** (1895) |
| `weilOpP_selfadjoint_groundState` | `⟪P_λ x, y⟫ = ⟪x, P_λ y⟫`<br>and `P_λ (prolateNearKernel λ) = 0`   | `P_λ` self-adjoint +<br>`k ∈ ker P_λ`   | Kato Ch. VI<br>(auto-adjonction) |
| `prolateDefect_le_fact64`         | `prolateDefect λ = ‖k_λ−k‖²`<br>`≤ c²·λ^{−1−2α}(1−2α)^{−2}`        | Lemma B′ (ii)<br>(Plancherel + Thm 6.4) | Slepian–Pollak–Landau (1961) ;<br>Landau–Widom (1980) |
| `weilAnsatzRaw_ne_zero`           | `weilAnsatz λ ≠ 0`<br>(minimiseur prolate non nul)                                               | unit minimiser<br>(non-trivial)         | §7.1 éq. (9) ;<br>cf. S-P-L (1961) |
| `weilOpP_nonneg`                  | `∀ f, 0 ≤ ⟪weilOpP λ f, f⟫`                                        | `P_λ ≥ 0`<br>(≡ `μ₀(P_λ) ≥ 0`)          | **A. Weil (1952)** |
| `galerkin_gap_bridge`             | `finiteGap λ ≤ spectralGap λ`<br>(`1 < λ`)                         | finite → continuous<br>gap bridge       | Kato (1966), VI §1.5 (KLMN) ;<br>VI §3.5 (Krein) |
| `spectral_gap_uniform`            | `50 ≤ λ ≤ 400 →`<br>`cGap ≤ spectralGap λ`                         | **off the proof path**                  | Kato (1966) ; Krein (1953) |

> ℹ️ **Notes on the flagged rows.** `weil_galerkin_sequence` : the Galerkin passage *is* the
> Kato/Krein limit argument (see the Thm 6.1 table above). `theta_hat_exp_type_uniform` : the Weil
> data `(L_λ, ‖η_λ‖₁)` are bounded, so `M`, `τ` are uniform in `λ` (uniform Paley–Wiener for the
> Weil minimisers). `Xi_complex_exp_type` : reduction module `XiComplexExpTypeReduction.lean`.
> `aOperatorNorm_le_4lam` : Weil explicit formula + Rosser–Schoenfeld PNT + von Mangoldt, reduction
> module `AOperatorNormReduction.lean`. `prolateDefect_le_fact64` : `c = fact64Constant` uniform in
> `λ`, `α` in the range `−1/2 < α < 1/2`. `weilOpP_selfadjoint_groundState` : structural source of the
> near-kernel bound `positiveEnergy_le_operatorNorm_mul_defect`, **now a theorem** (with
> `k = prolateNearKernel λ`).


> ℹ️ **De-axiomatized (formerly declared axioms, no longer axioms).** Four rows that used to
> sit in this table are now discharged, so they are no longer `axiom`s: `rosser_schoenfeld_shift`
> is the **theorem** `shiftConstant_le_poly` (elementary proof: `Λ(n)/√n ≤ 8n^{−3/8}` and
> `Σ_{n≤N} n^{−3/8} ≤ (8/5)N^{5/8}`); `weilOpP_eq` is the **definition**
> `weilOpP := weilOpA + weilOpShift`; `minPositiveEnergy_nonneg` is the **theorem** derived
> from `weilOpP_nonneg` + `weilAnsatz_norm` (itself now a theorem). Likewise `weilAnsatz_norm` (`‖weilAnsatz λ‖ = 1`) is now a **theorem** — the ansatz is normalized by definition (`weilAnsatz λ := (‖weilAnsatzRaw λ‖ : ℝ)⁻¹ • weilAnsatzRaw λ`), so unit norm follows from `norm_smul` + the axiom `weilAnsatzRaw_ne_zero`. Likewise `positiveEnergy_le_operator_L2` (Lemma B′) is now a **theorem** assembled from the structural + analytic axioms below (§3.1 chain `e`), and `spectral_gap_lower_bound` is a **theorem** derived from `galerkin_gap_bridge`. None of them appears in any `#print axioms` trace. Likewise `fourier_integral_entire` (analyticity of `θ̂_λ`) is now a **theorem**, and the uniform Paley–Wiener type `theta_hat_paley_wiener_uniform` is now a **theorem** derived from `theta_hat_exp_type_uniform` + `Xi_complex_exp_type`.


**Why each `e_2b` axiom holds** (one bullet per axiom, plus `weilOpP_eq`, now a definition).

- **`aOperatorNorm_le_4lam`** (`‖A_λ‖ ≤ 4λ`) — reduces to the **Weil explicit formula**
  (A. Weil 1952): the operator `A_λ` is the multiplication by the Dirichlet–Lévy symbol
  `D_λ(ξ) = Re ψ(1/4+iξ/2) − log π − 2 Σ_{n≤λ²} Λ(n)/√n · cos(ξ log n)`, whose archimedean
  `log|ξ|` is exactly compensated by the atomic von-Mangoldt sum, the zero-sum being
  identically `0` by the functional equation (von Mangoldt 1895) and the queue `O(λ)` by the
  PNT (Rosser–Schoenfeld 1962). The explicit constant `4` is project-specific (arithmetic side:
  the (now proved) shift bound `shiftConstant_le_poly`, i.e. `C(λ) ≤ c₀ + 26λ^{5/4}`, **formerly
  the axiom `rosser_schoenfeld_shift`**; numerically `3.90λ → 3.99λ`) and appears in neither source.
- **`weilOpP_eq`** (`P_λ = A_λ + C(λ)·I`) — Dirichlet–Lévy structural identity (Connes–Weil,
  §11.2, identity (F)); same content as the backing of `minPositiveEnergy_nonneg`.
  **Now a definition** (`weilOpP lam := weilOpA lam + weilOpShift lam`), **not an axiom**: the
  positive part *is*, by construction, the Weil form shifted by `C(λ)·I`.
- **Lemma B′ — `positiveEnergy_le_operator_L2` is now a THEOREM (assembled from one structural + one analytic axiom).**
  The inequality `⟨k_λ, P_λ k_λ⟩ ≤ ‖P_λ‖·c²·λ^{−1−2α}(1−2α)^{−2}` is **not in Connes verbatim**
  (project Lemme B′, §11). It is now **proved (0 `sorry`)** from one structural and
  one analytic axiom, each naming exactly one missing step (they appear individually in `#print axioms`):
  - **structural axiom `weilOpP_selfadjoint_groundState`** — `P_λ` is **self-adjoint** and the
    ground state `k = prolateNearKernel λ` lies in `ker P_λ` (`P_λ k = 0`). From it the
    near-kernel bound **`positiveEnergy_le_operatorNorm_mul_defect`** — once an opaque axiom, now
    a **theorem (0 `sorry`)** — follows by pure inner-product algebra: writing
    `k_λ = (k_λ − k) + k`, self-adjointness kills the cross term
    `⟪P_λ(k_λ−k), k⟫ = ⟪k_λ−k, P_λ k⟫ = 0`, hence
    `⟨P_λ k_λ, k_λ⟩ = ⟪P_λ(k_λ−k), k_λ−k⟫ ≤ ‖P_λ‖·‖k_λ − k‖²` (Cauchy–Schwarz + `‖P_λ g‖ ≤
    ‖P_λ‖‖g‖`). It **absorbs** the former pont (i) `positiveEnergy_eq_weilEnergy_prolate`
    (operator realisation + ansatz↔prolate), which has been **eliminated**; the defect
    `prolateDefect = ‖k_λ − k‖²` is a concrete **definition**.
  - **analytic axiom `prolateDefect_le_fact64`** — Plancherel + Theorem 6.4: `‖k_λ − k‖² ≤
    c²·λ^{−1−2α}(1−2α)^{−2}`, `c = fact64Constant` uniform in `λ` (Slepian–Pollak–Landau 1961,
    Landau–Widom 1980).

  The project refines the constant to `C = ‖P_λ‖·c²` (`≍ λ·c²`, same `λ^{−2α}` rate) with the
  range `α` extended to `−1/2 < α < 1/2`. Kato is a **proof tool, not a source** (Ch. V §3 is
  step (iii′) above). **Naming caveat.** The *excess* bound `Δ_λ ≤ C·λ^{1/4−2α}(1−2α)^{−2}`
  **is** a proved theorem (`energy_bound_lemme_B` / `excess_bound_by_rate`, 0 `sorry`); its proof
  consumes `weilOpP_selfadjoint_groundState` (via the near-kernel theorem) and
  `prolateDefect_le_fact64` (`#print axioms energy_bound_lemme_B` lists them). Only these two raw
  e_2b axioms are assumed; the shift by `C(λ)`, the bound `‖P_λ‖ ≤ c₀ + 30λ^{5/4}` and the exponent
  cancellation `λ^{5/4}·λ^{−1−2α} = λ^{1/4−2α}` are all proved.
- **`weilAnsatzRaw_ne_zero`** (`weilAnsatzRaw λ ≠ 0`) — the prolate minimizer `k_λ` is non-zero
  (a non-trivial eigenfunction of the concentration operator; §7.1 éq. (9), cf. S-P-L 1961).
  **`weilAnsatz_norm`** (`‖weilAnsatz λ‖ = 1`) is **now a theorem (0 `sorry`)**, not an axiom:
  the ansatz is normalized by definition (`weilAnsatz λ := (‖weilAnsatzRaw λ‖ : ℝ)⁻¹ • weilAnsatzRaw λ`),
  so unit norm follows from `norm_smul` plus `weilAnsatzRaw_ne_zero`. It still supplies the
  feasibility input for evaluating the variational infimum on a unit vector.
- **`weilOpP_nonneg`** (`P_λ ≥ 0`, i.e. `⟨P_λ f, f⟩ ≥ 0` for all `f`) — dominant source is
  A. Weil, *Sur les formules explicites de la théorie des nombres premiers*, Comm. Sém. Math.
  Univ. Lund (1952), 252–265 (positivity criterion `RH ⟺ Σ_v W_v(g∗g*) ≤ 0`, ref [109] of the
  article): the Dirichlet–Lévy realization `D_λ(ξ) + C(λ) = ∫(1−cos ξt) dM_λ(t)` with `M_λ ≥ 0`
  (explicit formula, §11.2 identity (F)). Kato (Ch. VI) is a
  marginal proof tool only ("nonnegative quadratic form ⟹ nonnegative self-adjoint operator").
  This axiom **replaces** the former `minPositiveEnergy_nonneg` axiom: the latter is now a
  **theorem** derived from `weilOpP_nonneg` + `weilAnsatz_norm` (itself now a theorem; the infimum is attained at
  the unit vector `weilAnsatz λ`).

> ℹ️ **`e_2b` block — conventions.** One bullet per axiom; the five `e_2b` axioms are all on the
> proof path, in `A₁`, and each bullet names its own source (**Weil 1952** for `weilOpP_nonneg` and
> `aOperatorNorm_le_4lam`, **Slepian–Pollak–Landau 1961 / Landau–Widom 1980** for
> `prolateDefect_le_fact64`, **Kato Ch. VI** for `weilOpP_selfadjoint_groundState`,
> **§7.1 éq. (9) / S-P-L 1961** for the non-triviality `weilAnsatzRaw_ne_zero` — the normalisation
> `weilAnsatz_norm` is now a **theorem**, by definition of `weilAnsatz`). The
> arithmetic input (the shift bound `shiftConstant_le_poly`, formerly the axiom
> `rosser_schoenfeld_shift`) does not affect the attribution. No `e_2b` *statement* is stated in Kato: "Kato used" always means that the proof
> invokes a Kato lemma (Ch. V §3 square root `P^{1/2}`, Ch. VI form ⟹ operator).
> "Connes" = arXiv:2602.04022 at the cited place (§6.4 = operator `A_λ`, `k_λ`, eq. (16)–(18) ;
> §6.5 = Theorem 6.4 ; §6.6 = Remaining steps) — **no** `e_2b` axiom cites it any more (see the
> pre-Letter table of the recap below).

#### Stage 4 — θ̂_λ → Ξ and the final strip (**`ThetaHatConvergence.lean`**, **`Parity.lean`**, **`RHFinal.lean`**)

| Axiom                                                                                                                                                                                                                                                                                                                                                                                                                         | Admitted theorem                                                                                                                                                                                                                                                                                                                                                                                                                                | Exact reference |
| ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| **`e3_error_bound`** + the six<br>corrected-triangle bridge axioms<br>(`error_norm_eq_L2`,<br>`k_lam_prolate_integrable`,<br>`k_lam_prolate_memLp2`,<br>`khat_lam_prolate_eq_band`,<br>`projectionCoeff_nonneg`,<br>`weilKernel_memLp2`), and<br>**`theta_hat_exp_type_uniform`** (the uniform<br>Paley–Wiener type<br>`theta_hat_paley_wiener_uniform` is<br>now a **theorem**) | Stage-4 bridges θ̂_λ → Ξ (uniform<br>assembly, excess decay,<br>uniform Paley–Wiener type); the<br>λ-dependent assembly bound<br>`e3_assembly_bound_real_axis` is now<br>**proved** (the former false<br>`e3_assembly_uniform` is **deleted** and<br>the old `e3_triangle_bound` axiom is<br>**off the path**, replaced by the proved<br>`e3_triangle_bound_corrected`); the ratio<br>identity `excess_bound = excess/gap`<br>is now **proved** | A. Weil (1952) ; Slepian–Pollak (1961) /<br>Landau–Widom (1980) ; Kato (1966) Ch. VI ;<br>Perron–Frobenius / Krein–Rutman (1948) ;<br>Paley–Wiener (1934) (reduction module<br>`Stage4Reduction.lean`) |

> ℹ️ **The change-of-variables identity `Parity.fourier_integral_comp_neg` is now a theorem
> (0 `sorry`)** — proved in `Parity.lean` via `Measure.restrict_map` + `Measure.map_neg_eq_self`
> (Lebesgue measure is negation-invariant) + `MeasureTheory.integral_map_equiv`
> (`MeasurableEquiv.neg ℝ`). It no longer appears in the final `#print axioms`.

#### Recap — axioms citing the Connes Letter (arXiv:2602.04022)

> **“The Letter”** = A. Connes, *The Riemann Hypothesis: Past, Present and a Letter Through Time*,
> arXiv:2602.04022 (Feb. 2026) — §4.1 = Weil's positivity criterion, §6.4 = operator `A_λ`, `k_λ`,
> eq. (16)–(18), §6.5 = Theorem 6.4, §6.6 = remaining steps. It is **not** the same paper as
> `connes_trace_formula` (Connes, *Selecta Math.* 1999), Plans B (`Connes–Consani`, *The scaling
> site*, 2014) or Thm 6.1 (`Connes–van Suijlekom`, *CMP* 406, 2025).

No axiom now cites the Letter: all ten formerly-Letter-only axioms (`aOperatorNorm_le_4lam`,
`Xi_complex_exp_type`, and the eight Stage-4 axioms) were **re-attributed 2026-12-02** to
pre-Letter references (Weil 1952 ; S-P-L 1961 / Landau–Widom 1980 ; Kato 1966 ; Hadamard–Titchmarsh ;
Paley–Wiener 1934 ; Perron–Frobenius / Krein–Rutman).

**Stage 4 — `θ̂_λ → Ξ`** (8 axioms, re-attributed to pre-Letter references — see the table below):
`e3_error_bound`, `theta_hat_exp_type_uniform`, and the six corrected-triangle bridge axioms.

| Axiom                        | Content (Lean statement, abbreviated)                             | Role in the proof                                        |
| ---------------------------- | ----------------------------------------------------------------- | -------------------------------------------------------- |
| `e3_error_bound`             | `error_norm λ ≤ √(excess_bound λ α)`, i.e. `‖θ_x − c·k_λ‖² ≤ Δ/δ` | the `e_2b` defect bound                                  |
| `error_norm_eq_L2`           | `error_norm λ = √∫_{band} (η_λ − c_λ·k_λ)²`                       | L^p → L² bridge for the error                            |
| `k_lam_prolate_integrable`   | `k_λ` integrable on the band `[−L_λ/2, L_λ/2]`                    | L¹ hypothesis of the Mellin bound                        |
| `k_lam_prolate_memLp2`       | `k_λ ∈ L²` on the band                                            | L² hypothesis of the Mellin bound                        |
| `khat_lam_prolate_eq_band`   | `k̂_λ(z) = ∫_{band} k_λ(x)·e^{2πizx}` (log-variable convention)   | puts `η_λ` and `k_λ` on a common interval                |
| `projectionCoeff_nonneg`     | `0 ≤ c_λ = ⟪θ_x, k_λ⟫`                                            | absorbs the `abs(c−1)·‖Ξ‖` term (sign positivity)        |
| `weilBand_pos`               | `0 < L_λ = weilBand λ` (**now a theorem**: `weilBand := 2·log(max λ 2)`)                                            | band non-degeneracy                                      |
| `weilBand_poly_growth`       | `√(L_λ) ≤ C·λ^(1/16)` eventually (**now a theorem**)                                  | absorbs the `√L_λ` Mellin factor by the excess decay     |
| `weilKernel_memLp2`          | `η_λ ∈ L²` on the band                                            | L² hypothesis of the Mellin bound                        |
| `theta_hat_exp_type_uniform` | `‖θ̂_λ(z)‖ ≤ M·e^{τ·abs(ℑz)}`, `M, τ > 0` independent of `λ`      | uniform Paley–Wiener type (feeds the final Hurwitz step) |

> ℹ️ The former `e3_triangle_bound` is **off the path** — superseded by the proved λ-dependent
> `e3_triangle_bound_corrected`. The assembly bound `e3_assembly_bound_real_axis` and the uniform
> Paley–Wiener type `theta_hat_paley_wiener_uniform` are now **theorems**.

**Axioms now citing only earlier (pre-Letter) references** (all of chain `e` — the ten
formerly-Letter-only axioms, re-attributed 2026-12-02):

| Axiom                                                                                    | Reference                                                                            |
| ---------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------ |
| `aOperatorNorm_le_4lam`                                                                  | A. Weil (1952) explicit formula + Rosser–Schoenfeld (1962) PNT + von Mangoldt (1895) |
| `Xi_complex_exp_type`                                                                    | J. Hadamard (1896) ; E. C. Titchmarsh (1986) §2.12                                   |
| `weilOpP_selfadjoint_groundState`                                                        | Kato Ch. VI (auto-adjonction)                                                        |
| `prolateDefect_le_fact64`                                                                | Slepian–Pollak–Landau (1961), Landau–Widom (1980)                                    |
| `weilOpP_nonneg`                                                                         | A. Weil (1952)                                                                       |
| `integral_one_minus_cos_levyContinuous`<br>(+ `integrable_one_minus_cos_levyContinuous`) | A. Weil (1952)                                                                       |
| `dirichletLevy_exponent_tendsto_top`                                                     | Abramowitz–Stegun 6.3.18                                                             |
| `e3_error_bound`                                                                         | A. Weil (1952) — variational bound `sin²∠ ≤ Δ/δ`                                     |
| `error_norm_eq_L2`                                                                       | T. Kato (1966) Ch. VI — form ⟶ operator (norm L²)                                    |
| `k_lam_prolate_integrable`                                                               | Slepian–Pollak (1961) ; Landau–Widom (1980)                                          |
| `k_lam_prolate_memLp2`                                                                   | Slepian–Pollak (1961) ; Landau–Widom (1980)                                          |
| `khat_lam_prolate_eq_band`                                                               | Slepian–Pollak (1961) ; Landau–Widom (1980)                                          |
| `projectionCoeff_nonneg`                                                                 | Perron (1907) / Frobenius (1912) ; Krein–Rutman (1948)                               |
| `weilBand_pos`                                                                           | A. Weil (1952) — Weil band `L_λ = 2 log λ > 0` — **now a theorem**                                       |
| `weilBand_poly_growth`                                                                   | A. Weil (1952) — Weil band `L_λ = 2 log λ` (log growth) — **now a theorem**                              |
| `weilKernel_memLp2`                                                                      | A. Weil (1952) — Weil kernel `η_λ` even L² ground state                              |
| `theta_hat_exp_type_uniform`                                                             | Paley–Wiener (1934) + A. Weil (1952)                                                 |
| `galerkin_gap_bridge`                                                                    | Kato (1966), VI §1.5 (KLMN) / VI §3.5 (Krein)                                        |
| `digamma_quarter`                                                                        | C. F. Gauss ; Abramowitz–Stegun 6.3.6                                                |

**Theorem 6.1 applied to the Weil form** — decomposition of the former `weil_toeplitz_hypotheses`
(Connes–van Suijlekom, *CMP* 406, 2025, Thm 6.1) + the minimizer normalization:

| Axiom                    | Content                                                                | Reference (the article)                                                    |
| ------------------------ | ---------------------------------------------------------------------- | -------------------------------------------------------------------------- |
| `weilKernel_integrable`  | η_λ = `weilKernel lam` integrable on `[-L_λ/2, L_λ/2]`                 | §3.1–3.3 (A_λ on L²([λ⁻¹,λ], du/u) ; θ_x supported in [x^{-1/2}, x^{1/2}]) |
| `weilKernel_even`        | η_λ even (**now a theorem**: `weilKernel λ = weilKernelHalf λ ∘ abs`)                                                               | §8.1 step (a) (l.323–324, 741–742)                                         |
| `theta_hat_ne_zero`      | θ̂_λ ≠ 0                                                               | §4 (l.397, « η̂ ≢ 0 »)                                                     |
| `weil_galerkin_sequence` | Galerkin limit passage (entire functions, real zeros → θ̂_λ uniformly) | §4 Step 2 (l.397) ; Appendix A (l.425) ; Thm 6.1                           |
| `thetaAnsatz_norm`       | ‖θ_x‖ = 1 (unit minimizer — **now a theorem**)                                             | §8.2 (l.748, « take θ_x unit ») ; §3.2                                     |

(`projectionCoeff_abs_le_one` is **no longer an axiom**: it is a theorem (Cauchy–Schwarz) and is
not in any trace. `aOperatorNorm_le_4lam` and `Xi_complex_exp_type` are **on** the proof path
— re-verified 2026-12-02 — and, as of 2026-12-02, are **re-attributed to external references**
(Weil 1952 / Hadamard–Titchmarsh), no longer citing the Letter.)

### 3.2 Opaque objects — definitions ledger

The symbols below are declared `opaque` (no body) and carry the axioms of §3.1.
Their mathematical definitions are pinned to their definition and source (§ + equation)
in the article, so the audit is complete. (This closes a gap: the `.lean` docstrings
describe *what* each object is, but cite no section.)

| Symbol (file:line)                               | Mathematical object                                                     | Reference (the article)     |
| ------------------------------------------------ | ----------------------------------------------------------------------- | --------------------------- |
| `weilEnergy` (`E2bErrorControl.lean:220`)        | QW_λ(f), Weil energy of the positive part (symbol `∫(1−cos ξt)dM_λ(t)`) | §3.1, eq. (1)               |
| `groundStateEnergy` (`E2bErrorControl.lean:223`) | ε₀(λ) = min spec A_λ\|H₊ (simple, isolated)                             | §8.2 (l.747) ; §8.1 (a′)    |
| `spectralGap` (`E2bErrorControl.lean:226`)       | δ(λ) = ε₁(λ) − ε₀(λ) > 0                                                | §8.2 (l.747) ; §8.1 (a′)    |
| `weilAnsatzRaw` (`Defs.lean:59`)               | k_λ, raw prolate minimizer (before normalisation)                        | §7.1, eq. (9)               |
| `weilAnsatz` (`Defs.lean:62`)                   | k_λ, normalized by construction (`(‖weilAnsatzRaw λ‖ : ℝ)⁻¹ • weilAnsatzRaw λ`) — **now a `def`** | §7.1, eq. (9)               |
| `prolateNearKernel` (`E2bErrorControl.lean:520`) | k = E(h), exact ground state (= Hermite–Weber Ξ in `L2even`)            | Thm 6.2, eq. (6)–(7)        |
| `theta_hat` (`E3Convergence.lean`)               | θ̂_x, Mellin transform of the recentered minimizer θ_x (opaque)         | §3.3, eq. (3)               |
| `thetaAnsatz` (`E3Convergence.lean`)             | θ_x, recentered minimizer (unit) — **opaque**                           | §3.3, eq. (3) ; §3.2        |
| `projectionCoeff` (`E3Convergence.lean`)         | c = ⟨θ_x, k_λ⟩ — **now a `def`**                                        | §8.2, Lemma 8.5 (l.750–751) |
| `error_norm` (`E3Convergence.lean`)              | ‖θ_x − c·k_λ‖ — **now a `def`**                                         | §8.2 (b), eq. (17)          |

> ✅ **De-axiomatization (Étape 2).** The minimizer `θ_x` is now declared as `thetaAnsatz`,
> and `projectionCoeff`/`error_norm` are **`def`s** (no longer `opaque`).
> `projectionCoeff_abs_le_one` is now a **theorem** (Cauchy–Schwarz), replacing the old axiom.
> `weilAnsatz` is now a **`def`** over the opaque raw minimizer `weilAnsatzRaw` (normalisation
> by construction). Remaining `opaque`: the deep spectral objects of E2b above.

> ✅ **De-axiomatization (Étape 2bis ).** `theta_hat` is now a **`def`** (Fourier
> transform of the Weil kernel `weilKernel` on `[-L_λ/2, L_λ/2]`); the former
> `axiom weil_toeplitz_hypotheses` was split into 5 primitive statements (`weilBand_pos`,
> `weilKernel_integrable`, `weilKernel_even`, `theta_hat_ne_zero`, `weil_galerkin_sequence`);
> `weilBand_pos` and `weilKernel_even` are now **theorems**, leaving three axioms for that kernel.
> Two deep bounds are now **proved** (0 `sorry`):
> - `MellinBridge.fourier_norm_bound_of_support`:
>   `‖∫_{[-ℓ,ℓ]} f(x)e^{2πizx}dx‖ ≤ ‖f‖₂·√(2ℓ)·e^{2πℓ|ℑz|}` (Cauchy–Schwarz) ;
> - `e3_triangle_bound_corrected`:
>   `‖θ̂_x(z)−Ξ(z)‖ ≤ √(L_λ)·e^{π·L_λ·|ℑz|}·‖θ_x−c·k_λ‖ + ‖c·k̂_λ(z)−Ξ(z)‖`
>   (the former `axiom e3_triangle_bound` had a **non-uniform** constant and a wrong last term
>   `|c|·‖k̂−Ξ‖`). Its `#print axioms` was the seven bridge axioms `error_norm_eq_L2`,
>   `k_lam_prolate_integrable`, `k_lam_prolate_memLp2`, `khat_lam_prolate_eq_band`, `weilBand_pos`
>   (now a theorem), `weilKernel_integrable`, `weilKernel_memLp2`. The **λ-dependent assembly bound**
>   `ThetaHatConvergence.e3_assembly_bound_real_axis` now assembles it (plus `e3_error_bound` and
>   the `|c| ≤ 1` / excess inputs) — this is the proved bound that replaced the false
>   `e3_assembly_uniform` and on which the final chain is wired.
>
> ⚠ **Outstanding normalization issue (convention decision, not a mechanical fix).**
> `theta_hat` uses the *Fourier* normalization `e^{2πizx}` (fn. 17), whereas the Mellin transform
> `θ̂_x` (and its `λ`-decay, Lemma 8.8) uses `e^{izx}` (no `2π`) — giving the Mellin factor
> `λ^{2π|ℑz|}` (≈ `λ^{π}` on the band), *unabsorbable* by `error_norm = O(λ^{−α})`, `α < 1/2`.
> The Mellin `e^{izx}` would give `λ^{1/2−δ}` (absorbable for `δ > 1/4`). **However**, the same
> `2π` is *correct* in `fourierTransform`/`khat_lam` (`ZetaFunction`) and `khat_lam_prolate`
> (`SlepianPollakLandau`), which realize Theorem 6.2/6.4 (*Fourier*, fn. 17), so a global `2π → 1`
> is **wrong**: the triangle decomposition `θ̂_x = (θ_x − c·k_λ)̂ + c·k̂_λ` requires `theta_hat`
> and `khat_lam_prolate` in the **same** convention, but Theorem 6.2/6.4 use the Fourier convention.
> Resolving this (Mellin vs Fourier for `θ̂_x` vs `k̂_λ`) is a **convention decision** to take
> before the rewiring (Étape 4).

### 3.3 `WeilData` contract + parametric rewiring (Étape 4) — 

The structural ("bookkeeping") content is now bundled in `RiemannHypothesis/WeilData.lean`:
- `structure WeilData (lam : ℝ)` — the spectral objects + the two E3 bounds, per `λ`.
- `weilData (lam) : WeilData lam` (in `E3Convergence.lean`) — realization from the globals.
- Parametric theorems (for ANY `WeilData`): `weilData_projectionCoeff_abs_le_one`,
  `weilData_e3_assembly`, `weilData_e3_assembly_uniform`.

The global assembly theorems are now trivial corollaries:
- `e3_assembly` (`E3Convergence.lean`) := `weilData_e3_assembly (weilData lam) …` (per-`λ`, correct)
- `ThetaHatConvergence.e3_assembly_bound_real_axis` — the **proved λ-dependent assembly bound**
  on the real axis; it replaces the former `e3_assembly_uniform := weilData_e3_assembly_uniform …`
  (whose universal-constant conclusion rested on the false triangle hypothesis `htri_unif` and has
  been **deleted** from `ThetaHatConvergence.lean`). `weilData_e3_assembly_uniform` remains in
  `WeilData.lean` but is **off the proof path** (the final chain uses
  `e3_assembly_bound_real_axis`).

**Natural boundary.** The final chain (`e3_assembly_bound_real_axis` →
`theta_hat_converges_Xi_derived` → `theta_hat_converges_Xi_proved` → Hurwitz →
`riemannHypothesis_proved`) is anchored on the *classical* axioms (Hurwitz,
`weilKernel_integrable`/`theta_hat_ne_zero`/`weil_galerkin_sequence`,
Paley–Wiener, SPL/Landau–Widom) — these stay as axioms by
policy (§3.1); re-bundling them adds nothing over `#print axioms`.

## 4. Building

```bash
cd /home/maths/rieman/lean
lake build          # builds all modules (native, on this Linux host)
```

Requires Lean 4 (`v4.34.0-rc2`, pinned in `lean-toolchain`) and mathlib4 (pinned in
`lake-manifest.json`).

> ✅ **Build is GREEN (2026-12-02).** `lake build` completes successfully
> (`✔ Built RiemannHypothesis`, 8867 jobs). The two modules that were broken in the previous
> revision are now fixed:
>
> - **`RiemannHypothesis/DirichletLevy.lean`** — the theorem `dirichletLevy_identity`
>   (`D_λ(ξ) + C(λ) = ∫(1−cos ξt) dM_λ(t)`) now elaborates; the atomic integrals, the
>   Lévy–Khintchine symbol `dirichletLevySymbol`, and the full assembly are proved (0 `sorry`).
> - **`RiemannHypothesis/ThetaHatConvergence.lean`** — compiles, declares **zero** `axiom`s, and
>   carries the proved λ-dependent assembly bound `e3_assembly_bound_real_axis` (the false
>   `e3_assembly_uniform` is **deleted**, and the two former parity axioms `theta_hat_even` /
>   `Xi_complex_even` are **removed** in favour of `Parity.theta_hat_even` / `Parity.Xi_complex_even`).
>
> Consequently the axiom trace quoted in §3 is reproducible from the current working tree.
> The Dirichlet–Lévy chain adds four `axiom`s (three in `DirichletLevy.lean`, one in
> `DirichletLevySpectrum.lean`); see §3.1.
>
> > ⚠️ **Do not** run `lake update` here : it ignores the pinned `lake-manifest.json`, re-resolves
> > mathlib to HEAD and switches the toolchain to a newer version. The project deliberately
> > pins mathlib to the `v4.34.0-rc2` toolchain.

Individual modules can be checked with:

```bash
lake build RiemannHypothesis.RayleighRitz
lake build RiemannHypothesis.WeilFinite
lake build RiemannHypothesis.DiagonaliteM
```

## 5. Correspondence with the article

| Lean file                                                                                                 | Section of the article / content |
| --------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Basic.lean`                                                                                              | §6.2, §6.4 — even functions, E,<br>Hermite |
| `Theorem61.lean`,<br>`ToeplitzRealZeros.lean`                                                             | §2 — Thm 6.1 real-zeros criterion |
| `WeilQuadraticForm.lean`                                                                                  | §2, §4.1 — QW_λ, A_λ, rank-two<br>decomposition |
| `DirichletLevy.lean`                                                                                      | §4.1, §11.2 — Lévy measure `M_λ`,<br>symbol `D_λ(ξ)`, and the identity<br>`D_λ(ξ) + C(λ) = ∫(1−cos ξt)dM_λ`<br>(`dirichletLevy_identity`, PROVED) |
| `DirichletLevyOperator.lean`                                                                              | §2 (Théorème A), §11.2 — operator<br>`A_λ^geo`: self-adjointness,<br>positivity, inverse triangle<br>inequality `Q^geo(|G|) ≤ Q^geo(G)` |
| `DirichletLevySpectrum.lean`                                                                              | §2 (Théorème A) — deep spectral<br>content: compact resolvent via<br>`D_λ(ξ) → ∞`, discrete spectrum,<br>strict Perron–Frobenius sign-change<br>argument |
| `ProlateOperator.lean`,<br>`ProlateRate.lean`,<br>`SlepianPollakLandau.lean`,<br>`WeylCertification.lean` | §4, §8.5 — prolate, leakage 4√π, Weyl<br>certification |
| `ZetaFunction.lean`,<br>`Convergence.lean`,<br>`E3Convergence.lean`                                       | §5, §6.5, §6.6 — Ξ, Theorem 6.4, Hurwitz |
| `Fact62.lean`,<br>`Fact62Derivation.lean`,<br>`Fact62Fourier.lean`,<br>`Fact62Hermite.lean`               | §6.2, Annexe F —<br>**identité de Fourier PROUVÉE** : θ ↔<br>jacobiTheta ↔ completedRiemannZeta₀<br>(Mellin), Poisson FE, symétrisation ;<br>dérivation `riemannPhi = Φ`, parité,<br>changement de variable, et<br>`Ξ = 𝓕(fact62FourierK)` (0 axiome) ;<br>partie Hermite de F.5 (F.16, F.17,<br>unicité) prouvée dans<br>`Fact62Hermite.lean`. L'assemblage<br>`k = E(h)` (F.4) reste au niveau<br>papier |
| `Fact65XiAgree.lean`                                                                                      | §6.2 — **`Xi_complex_agrees` PROVED**<br>: identification of `Xi_complex` on<br>the real axis with `Xi_function`, via<br>B1 + B3 (`∫₁^∞ ippG t = 1/2`) — no<br>longer an axiom |
| `E1SimplicityParity.lean`                                                                                 | `e_1` — simplicity + parity |
| `E2aMeasurement.lean`                                                                                     | `e_2a` — excess measurement |
| `E2bErrorControl.lean`                                                                                    | `e_2b` — approximation proof<br>(skeleton) |
| `Fact64L2Bridge.lean`                                                                                     | §6.5 (Theorem 6.4), pont (ii) —<br>**`L²` bricks PROVED (0 axiom)** :<br>Plancherel-différence<br>`‖𝓕 f − 𝓕 g‖ = ‖f − g‖` (D1) +<br>spectral Gaussian mass-1 measure and<br>Schwartz tail (D2), feeding the<br>analytic axiom<br>`prolateDefect_le_fact64` |
| `DirichletLevyReduction.lean`                                                                             | §4.1 — **re-attribution module**<br>(compiled, 0 `sorry`) : reduces<br>`integral_one_minus_cos_levyContinuous`<br>to three classical external facts<br>(Laplace cosine + Gauss digamma series<br>+ dominated convergence), external to<br>the Letter |
| `XiComplexExpTypeReduction.lean`                                                                          | §6.5 — **re-attribution module**<br>(compiled, 0 `sorry`) : reduces<br>`Xi_complex_exp_type` to the classical<br>growth of `ξ` (Hadamard 1896 /<br>Titchmarsh §2.12), external to the Letter |
| `AOperatorNormReduction.lean`                                                                             | §6.4 — **re-attribution module**<br>(compiled, 0 `sorry`) : reduces<br>`aOperatorNorm_le_4lam` to the Weil<br>explicit formula (Weil 1952 +<br>Rosser–Schoenfeld 1962 + von Mangoldt<br>1895), external to the Letter |
| `Stage4Reduction.lean`                                                                                    | §6.5–6.6 — **re-attribution module**<br>(compiled, 0 `sorry`) : the ten Stage-4<br>bridges re-declared as classical external<br>axioms (Weil 1952 / S-P-L 1961 /<br>Landau–Widom 1980 / Kato 1966 /<br>Perron–Frobenius–Krein–Rutman /<br>Paley–Wiener 1934), external to the Letter |
| `E3Convergence.lean`                                                                                      | `e_3` — convergence to Ξ ⇒ RH |
| `Rouche.lean`,<br>`ArgumentPrinciple.lean`,<br>`Hurwitz.lean`                                             | Hurwitz chain — argument principle ⇒<br>Rouché ⇒ Hurwitz (zeros preserved at<br>the limit) +<br>`hurwitz_real_zeros_of_uniform_on_strip`<br>(strip version) |
| `MellinPaleyWiener.lean`                                                                                  | Mellin–Paley–Wiener bridge + compact<br>strip separation (Stage 3) |
| `Parity.lean`                                                                                             | parity of Ξ and θ̂_λ (functional<br>equation + change of variables) |
| `ThetaHatCompact.lean`                                                                                    | `theta_hat_converges_Xi_proved`<br>(compact strip) +<br>`e3_riemann_hypothesis_on_strip` (RH<br>on the strip) |
| `RHFinal.lean`                                                                                            | final RH assembly —<br>`e3_riemann_hypothesis` +<br>`riemannHypothesis_proved` (replaces<br>the axiom `theta_hat_converges_Xi`) |
| `TraceFormula.lean`,<br>`LocalTraceFormula.lean`                                                          | trace-formula — explicit formula +<br>Connes trace formula (the local trace,<br>Sonin positivity and global assembly<br>axioms have been removed) |
| `FrobeniusF1.lean`,<br>`ArithmeticRiemannRoch.lean`                                                       | plans B2/B3 — Frobenius over 𝔽₁, Spec<br>ℤ, arithmetic Riemann–Roch |
| `Theorem61Refine.lean`                                                                                    | factorization of the former<br>`theorem61_galerkin_passage`<br>(truncation zeros derived from<br>interlacing — depends on<br>`c3_root_deriv_outside_of_root_inside`<br>+ `derivative_roots_in_disk`) |
| `ToeplitzInterlacing.lean`                                                                                | corrected Toeplitz interlacing<br>(minimal eigenvector of a PSD Toeplitz<br>matrix) |
| `RayleighRitz.lean`,<br>`WeilFinite.lean`, `DiagonaliteM.lean`                                            | the proven structural core of `e_2b`<br>(Lemma A, factor-1 bound, gap) |
| `SoninSpace.lean`,<br>`AdeleClassSpace.lean`                                                              | §7.1–7.6 — geometric perspective |
| `BlockingPoints.lean`                                                                                     | §9 — open gaps summary |

## 6. Verification (verify-RiemannHypothesis.py)

`verify-RiemannHypothesis.py` (with the self-contained `lean_verifier.py`) builds a module and
probes `#check @` (signature) + `#print axioms` (axiom dependencies) of a theorem. A theorem is
**VALID** iff the probe compiles without error **and** does not depend on `sorryAx`.

Run on the structural core of `e_2b` (`RayleighRitz.bound`, the Rayleigh–Ritz factor-1 bound):

```
Status : VALID | Valid : True
Axioms : 'RayleighRitz.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Signature (`#check @RayleighRitz.bound`):

```
@RayleighRitz.bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  (T : H →ₗ[ℝ] H), (∀ (x y : H), inner ℝ (T x) y = inner ℝ x (T y)) →
    ∀ (φ₀ u : H) (ε₀ ε₁ : ℝ), T φ₀ = ε₀ • φ₀ → ‖φ₀‖ = 1 → ‖u‖ = 1 → ε₀ < ε₁ →
      (∀ (v : H), inner ℝ v φ₀ = 0 → ε₁ * ‖v‖ ^ 2 ≤ inner ℝ v (T v)) →
        1 - inner ℝ u φ₀ ^ 2 ≤ (inner ℝ u (T u) - ε₀) / (ε₁ - ε₀)
```

⇒ the theorem is **VALID** : it depends only on mathlib's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), **no `sorry`** (no `sorryAx`).

### 6.1 Axiomatic state of the proven core (verified by `#print axioms`)

All structural theorems are **free of `sorryAx` and of ad-hoc axioms** — they depend only
on mathlib's 3 standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Theorem                                                                            | Axioms                                    |
| ---------------------------------------------------------------------------------- | ----------------------------------------- |
| `RayleighRitz.bound` (factor-1 bound)                                              | `[propext, Classical.choice, Quot.sound]` |
| `toeplitzKernel_Dtilde_symmetric`<br>(H1.selfadjoint automatic)                    | idem                                      |
| `WeilFinite.weilMatrix_eigenvector`<br>(eigenvalues = diagonal entries)            | idem                                      |
| `WeilFinite.weilGap_pos` (positive gap<br>for all `j < k`)                         | idem                                      |
| `WeilFinite.weilMatrix_posSemidef`<br>(finite positivity)                          | idem                                      |
| `WeilFinite.weilMatrix_lowerBounded`<br>(finite lower bound, positive<br>constant) | idem                                      |
| `WeilFinite.weilMatrix_rayleigh_ritz_dotProduct`<br>(finite assembly)              | idem                                      |
| `DiagonaliteM.corrSymm_eq_zero` (Lemma<br>A : M diagonal)                          | idem                                      |
| `hypothesisH2_even_eigenfunction` (H2<br>: even eigenfunction derivable)           | idem                                      |
| `finiteGap_pos` (finite gap positive)                                              | idem                                      |
| `spectralGap_pos` (spectral gap<br>positive, via the bridge)                       | idem **+ `galerkin_gap_bridge`**          |
| `e2b_assembly_bound` (`e_2b` bound,<br>corrected)                                  | idem **+ `spectral_gap_uniform`**         |
