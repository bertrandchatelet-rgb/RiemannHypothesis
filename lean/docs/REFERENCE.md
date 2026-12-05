> 📚 **This is the full technical reference** of the project, kept for completeness.
> For a short overview, start from [`../README.md`](../README.md).
> Some paths quoted below predate a repository cleanup (`setup_local_lean.sh`,
> `setup_vm_lean.sh`, `fill-sorry.py`, `test_scan.py`, `*.bak-*` were removed); the Lean
> sources and the axiom census are current.
> §3, §5 and §6 are split out into [`axioms-full.md`](axioms-full.md),
> [`correspondence.md`](correspondence.md) and [`verification.md`](verification.md); short stubs
> remain below and link to them.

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
├── docs/ · lean-audit/       # documentation (REFERENCE.md, axioms-ref.md) + audit tooling
└── RiemannHypothesis/
    # ── Foundations ────────────────────────────────────────────────
    ├── Basic.lean            # Even functions, Toeplitz kernels, summation map E, Hermite h₀/h₄
    ├── SpectralHypotheses.lean  # KLMN / Krein / min-max hypotheses (deep spectral theory)
    ├── SpectralTheory.lean      # Spectral-theory glue lemmas
    ├── PointD.lean              # Point (d) — uniform height convergence
    # ── Stage A — the Letter (§5) ──────────────────────────────────
    ├── WeilQuadraticForm.lean   # Restricted Weil form QW_λ, operator A_λ, rank-two decomposition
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
    ├── DirichletLevyOperator.lean  # A_λ^geo: quadratic form, self-adjointness, positivity,
    │                               #   inverse-triangle inequality Q^geo(|G|) ≤ Q^geo(G)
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
    ├── Axioms.lean                     # single home of all 115 axioms (each with reference + traduction + simplifications docstring)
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
| `e3_error_bound`,<br>`theta_hat_exp_type_uniform`<br>(+ the six<br>corrected-triangle bridge axioms now on<br>the path; the former Weil-band axioms<br>`weilBand_pos` / `weilBand_poly_growth`<br>are now theorems) | **A. Weil (1952) + Paley–Wiener (1934)**<br>(uniform Paley–Wiener type ;<br>variational bound `sin²∠ ≤ Δ/δ`) | the `L²`/triangle bounds are<br>proved (`e3_triangle_bound_corrected`,<br>`theta_hat_paley_wiener_uniform`) ; the<br>λ-dependent assembly<br>`e3_assembly_bound_real_axis` is now<br>**proved** (the former false<br>`e3_assembly_uniform` is **deleted** and<br>the old axiom `e3_triangle_bound` is off<br>the path) |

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
and the eight Stage-4 bridges — were **re-attributed to pre-Letter references** (the two
former Weil-band axioms `weilBand_pos` / `weilBand_poly_growth` are now theorems). This is
**documentary/formal** (each bridge re-declared as a classical external axiom, then
re-exposed as a theorem `…_reduced`), **not** a de-axiomatization: the underlying
objects remain `opaque`, so `#print axioms` on these theorems shows only the external
provenance + the three base axioms, but the bridges cannot be *proved* until the Weil
explicit formula is formalized.

| Module                           | Contents |
| -------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| `XiComplexExpTypeReduction.lean` | `xi_growth_of_exp_type` (Hadamard 1896 / Titchmarsh §2.12) ⟹ `Xi_complex_exp_type_reduced` |
| `AOperatorNormReduction.lean`    | `operatorNorm_le_symbol_sup` + `weil_symbol_bound_le_4lam` (Weil 1952 + Rosser–Schoenfeld 1962 + von Mangoldt 1895) ⟹ `aOperatorNorm_le_4lam_reduced` |
| `Stage4Reduction.lean`           | eight genuine external bridges (Weil 1952 / S-P-L 1961 / Landau–Widom 1980 / Kato 1966 / Perron–Frobenius–Krein–Rutman / Paley–Wiener 1934) ⟹ the corresponding `…_reduced` Stage-4 theorems (the module also carries `weilBand_pos_reduced` / `weilBand_poly_growth_reduced`, now derived from theorems) |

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

> 🆕 **Current proof path: 22 named axioms.** After the 2026-12-05 *S-tier removal*, the
> four former “`S`”-tier axioms `weilBand_pos`, `weilBand_poly_growth`, `thetaAnsatz_norm`
> and `weilKernel_even` are **theorems**, so `riemannHypothesis_proved` now rests on
> **22** non-base axioms (`e3_riemann_hypothesis` on the strip uses 23, adding
> `xi_no_zero_outside_strip`). Earlier sections that quote 26/27 describe the pre-removal state.

> Full census — transitive `#print axioms` closure, per-axiom references, `opaque`-object
> ledger and the `WeilData` contract — in **[axioms-full.md](axioms-full.md)**.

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

> The file ↔ article table is in **[correspondence.md](correspondence.md)**.

## 6. Verification

> The verification tooling and the verified axiomatic state are in **[verification.md](verification.md)**.
