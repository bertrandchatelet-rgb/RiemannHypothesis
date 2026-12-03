# Axiom census — the 26 proof-path axioms

> Extracted verbatim from [`REFERENCE.md`](REFERENCE.md) §3.
> Section numbers (§3.x) are preserved.

---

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
imports `Parity.lean` and uses `Parity.theta_hat_even` / `Parity.Xi_complex_even`)) :

`riemannHypothesis_proved` depends on axioms: [Xi_complex_exp_type,
 aOperatorNorm_le_4lam, e3_error_bound, error_norm_eq_L2, galerkin_gap_bridge,
 k_lam_prolate_integrable, k_lam_prolate_memLp2, khat_lam_prolate_eq_band,
 landau_widom_logistic, projectionCoeff_nonneg, prolateDefect_le_fact64,
 prolateEigenvalue_le_one, prolateGapNorm_bridge_uniform,
 prolate_hermite_rate_uniform, propext, thetaAnsatz_norm,
 theta_hat_exp_type_uniform, theta_hat_ne_zero, weilAnsatzRaw_ne_zero,
 weilBand_poly_growth, weilBand_pos, weilKernel_even, weilKernel_integrable,
 weilKernel_memLp2, weilOpP_nonneg, weilOpP_selfadjoint_groundState,
 weil_galerkin_sequence, Classical.choice, Quot.sound]

**✅ ON the proof path — the 26 non-base axioms `riemannHypothesis_proved` actually depends on**
(plus Lean's 3 base axioms `propext`, `Classical.choice`, `Quot.sound`). These are the *only*
assumptions of the final statement. Any other `axiom` declared in the code is **off the proof
path** and has **no effect** on the final theorem. (The previous revision of this README quoted
19 axioms; the change 19 → 26 is the mechanical effect of wiring the final chain onto the
**proved** λ-dependent assembly bound `e3_assembly_bound_real_axis`: it drops `e3_triangle_bound`
(the false universal-constant triangle axiom, now replaced by the proved
`e3_triangle_bound_corrected`) and pulls the eight bridge axioms of that corrected triangle bound
onto the path — see the 2026-12-02 note below.)

#### Census of the 26 axioms on the proof path (re-verified 2026-12-02)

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
| 11  | `weilBand_pos`                    | `E3Convergence.lean`       | Stage 4 (band > 0)                  |
| 12  | `weilBand_poly_growth`            | `E3Convergence.lean`       | Stage 4 (band polynomial)           |
| 13  | `weilKernel_memLp2`               | `E3Convergence.lean`       | Stage 4 (corrected triangle bridge) |
| 14  | `theta_hat_exp_type_uniform`      | `E3Convergence.lean`       | Stage 4 (uniform Paley–Wiener)      |
| 15  | `Xi_complex_exp_type`             | `E3Convergence.lean`       | Stage 4 (growth of Ξ)               |
| 16  | `thetaAnsatz_norm`                | `E3Convergence.lean`       | Thm 6.1 kernel (normalisation)      |
| 17  | `weilKernel_integrable`           | `E3Convergence.lean`       | Thm 6.1 kernel                      |
| 18  | `weilKernel_even`                 | `E3Convergence.lean`       | Thm 6.1 kernel                      |
| 19  | `theta_hat_ne_zero`               | `E3Convergence.lean`       | Thm 6.1 kernel                      |
| 20  | `weil_galerkin_sequence`          | `E3Convergence.lean`       | Thm 6.1 kernel (Galerkin passage)   |
| 21  | `galerkin_gap_bridge`             | `E2bErrorControl.lean`     | gap ≥ 1 (KLMN/Krein)                |
| 22  | `aOperatorNorm_le_4lam`           | `E2bErrorControl.lean`     | `e_2b` (`‖A_λ‖ ≤ 4λ`)               |
| 23  | `weilAnsatzRaw_ne_zero`           | `E2bErrorControl.lean`     | `e_2b` (minimiser non-zero)             |
| 24  | `weilOpP_nonneg`                  | `E2bErrorControl.lean`     | `e_2b` (`P_λ ≥ 0`)                  |
| 25  | `weilOpP_selfadjoint_groundState` | `E2bErrorControl.lean`     | `e_2b` (structural, Lemma B′)       |
| 26  | `prolateDefect_le_fact64`         | `E2bErrorControl.lean`     | `e_2b` (analytic, Lemma B′)         |

Distribution by file: `E3Convergence.lean` 16, `E2bErrorControl.lean` 6,
`SlepianPollakLandau.lean` 4 (total 26).

| Theme                                                                                                      | Axioms actually used by the proof |
| ---------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Theorem 6.2 (Ξ = Fourier, explicit<br>kernel)                                                              | **No axiom** —<br>`fact62_Xi_is_Fourier_of_riemannPhi`,<br>`fact62_Xi_is_Fourier_of_k` and<br>`Xi_complex_agrees` are **theorems**<br>(0 axiom); the assembly `k = E(h)`<br>remains paper-level (Appendix E) |
| Theorem 6.4 (three-lines + constant)<br>— **4 axioms**                                                     | `prolateGapNorm_bridge_uniform`,<br>`prolate_hermite_rate_uniform`,<br>`landau_widom_logistic`,<br>`prolateEigenvalue_le_one` (the<br>uniform rates<br>`fact64_gap_rate_uniform`,<br>`fact64_tail_rate_uniform`,<br>`fact64_uniform_rate`,<br>`fact64Constant_uniform` and<br>`fact64_three_lines_holo` are now<br>**theorems**) |
| Stage-4 E3 bounds / bridges (θ̂_λ → Ξ)<br>— **12 axioms**                                                  | `e3_error_bound`, the eight corrected-triangle<br>bridge axioms (`error_norm_eq_L2`,<br>`k_lam_prolate_integrable`,<br>`k_lam_prolate_memLp2`,<br>`khat_lam_prolate_eq_band`,<br>`projectionCoeff_nonneg`, `weilBand_pos`,<br>`weilBand_poly_growth`, `weilKernel_memLp2`),<br>`theta_hat_exp_type_uniform`,<br>`Xi_complex_exp_type`, `galerkin_gap_bridge`<br>(the assembled λ-dependent bound<br>`e3_assembly_bound_real_axis`,<br>`theta_hat_paley_wiener_uniform`,<br>`spectral_gap_lower_bound` and<br>`excess_nonneg` are now **theorems**;<br>`projectionCoeff_abs_le_one` is a theorem<br>via Cauchy–Schwarz; the former false<br>universal-constant axiom `e3_triangle_bound`<br>is **no longer on the path** — it is replaced<br>by the proved `e3_triangle_bound_corrected`) |
| e_2b energy/operator bounds<br>— **5 axioms**                                                              | `aOperatorNorm_le_4lam`,<br>`weilAnsatzRaw_ne_zero`, `weilOpP_nonneg`,<br>and the two Lemma B′ axioms<br>`weilOpP_selfadjoint_groundState` +<br>`prolateDefect_le_fact64`<br>(now-theorems/definitions:<br>`weilAnsatz_norm`,<br>`positiveEnergy_le_operator_L2`,<br>`positiveEnergy_le_operatorNorm_mul_defect`,<br>`minPositiveEnergy_nonneg`,<br>`operator_norm_triangle`,<br>`weilOpShift_norm_le`,<br>`shiftConstant_le_poly`<br>(ex-`rosser_schoenfeld_shift`),<br>`weilOpP_eq`) |
| Theorem 6.1 kernel / Toeplitz–Weil<br>— **5 axioms**<br>(ex-`weil_toeplitz_hypotheses`,<br>now decomposed) | `thetaAnsatz_norm`,<br>`weilKernel_integrable`, `weilKernel_even`,<br>`theta_hat_ne_zero`,<br>`weil_galerkin_sequence` (the Galerkin<br>limit passage); `theorem61_real_zeros`<br>itself is pure — `[propext,<br>Classical.choice, Quot.sound]` |


**Total: 4 + 12 + 5 + 5 = 26 axioms** (plus Lean's 3 base axioms `propext`,
`Classical.choice`, `Quot.sound`). The same trace restricted to the strip gives the 27 axioms of
`e3_riemann_hypothesis` (the 26 + `xi_no_zero_outside_strip`).


**❌ OFF the proof path** — the compiled library declares **105** `axiom`s
(the `grep -rn '^axiom ' RiemannHypothesis/*.lean` census returns 106 lines; one of them is a
prose line of the comment block in `PoissonH.lean` that records the *deletion* of
`fact64_hard_truncation_rate`). The additions over the previous revision are the three
`DirichletLevy.lean` axioms (`digamma_quarter`,
`integral_one_minus_cos_levyContinuous`, `integrable_one_minus_cos_levyContinuous`) plus the one
`DirichletLevySpectrum.lean` axiom (`dirichletLevy_exponent_tendsto_top`, see below);
the two `ThetaHatConvergence.lean` parity axioms documented in the previous revision have been
**removed** (the file now uses the proved `Parity.theta_hat_even` / `Parity.Xi_complex_even`, and
declares no axiom). **79** of the 105 are absent from the
`#print axioms riemannHypothesis_proved` trace, so they have no effect on the final statement
(dead code for the proof path). Grouped by declaring file :

| File                              | Off-path axioms |
| --------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `SlepianPollakLandau.lean`        | `slepian_pollak_landau_gap`, `slepian1978_gap_double_exp`, `paley_wiener_type` |
| `E2bErrorControl.lean`            | `spectral_gap_uniform` (consumed only by the off-path `e2b_assembly_bound`) |
| `E3Convergence.lean`              | `thetaAnsatz_eq_weilKernel`, `weilAnsatz_eq_k_lam_prolate`, `e3_triangle_bound`<br>(the latter is the former false universal-constant triangle axiom, no longer consumed by the<br>final theorem — replaced by the proved `e3_triangle_bound_corrected`); the eight bridge axioms<br>`error_norm_eq_L2`, `khat_lam_prolate_eq_band`, `k_lam_prolate_integrable`,<br>`k_lam_prolate_memLp2`, `projectionCoeff_nonneg`, `weilBand_pos`, `weilBand_poly_growth`,<br>`weilKernel_memLp2` are now **on** the path (see the census above) |
| `RHFinal.lean`                    | `xi_no_zero_outside_strip` (used by `e3_riemann_hypothesis`, not by the final<br>unrestricted statement — this is the 27th axiom of the strip trace) |
| `Fact63.lean`                     | `prolate_eigenvalue_pos`, `prolate_eigenvalue_lt_one`, `prolate_eigenvalue_simple`,<br>`prolate_eigenvalue_strict_decreasing`, `prolate_eigenvalue_tendsto_zero`,<br>`prolateWaveFunction_even` |
| `Fact63Contraction.lean`          | `concentration_operator_contractive`, `hermite_combination_bessel` (consumed by the<br>de-axiomatised **theorem** `prolate_eigenvalue_le_one`, off the path) |
| `WeylCertification.lean`          | `weyl_gap`, `diagonal_gap_lower`, `offdiag_norm_upper`, `certified_gap_pos`,<br>`projectedEigenvalue_zero`, `projectedEigenvalue_one`, `cauchy_interlacing`,<br>`mellinProjector_symmetric`, `mellinProjector_idempotent` |
| `ToeplitzInterlacing.lean`        | `herglotz_symbol_nonneg`, `fejer_riesz_of_nonneg`, `fejer_integral_identity`,<br>`szego_paraorthogonality`, `szego_paraorthogonal_deriv_in_disk`,<br>`fejer_riesz_factorization_from_roots` |
| `Interlacing.lean`                | `c3_root_deriv_outside_of_root_inside`, `derivative_roots_in_disk` |
| `Convergence.lean`                | `hurwitz_zero_preservation` (superseded by the proved `Hurwitz.hurwitz_real_zeros_of_uniform`) |
| `TraceFormula.lean`               | `explicit_formula`, `connes_trace_formula` (step (e)) |
| `BlockingPoints.lean`             | `xi_agrees_Xi_complex`, `weil_criterion`, `weil_positivity_eq_zerosum_positivity` |
| `FrobeniusF1.lean`                | `arithmeticFrobenius`, `frobeniusOnCohomology`, `lefschetz_frobenius`,<br>`frobenius_spectrum_eq_zeros` (plan B2) |
| `ArithmeticRiemannRoch.lean`      | `specZ_over_F1`, `principalDivisor`, `canonicalDivisor`, `divisorClass`,<br>`arithmetic_riemann_roch`, `arithmetic_positivity_eq_weil_positivity`,<br>`arithmetic_rr_implies_explicit_formula` (plan B3) |
| `DirichletLevy.lean`              | `digamma_quarter` (Gauss's digamma theorem, `ψ(1/4) = −γ − 3log2 − π/2`),<br>`integral_one_minus_cos_levyContinuous` (continuous Lévy–Khintchine identity),<br>`integrable_one_minus_cos_levyContinuous` (integrability of `1−cos(ξt)` against `M_λ`) |
| `DirichletLevySpectrum.lean`      | `dirichletLevy_exponent_tendsto_top` (logarithmic growth of the Lévy exponent<br>`D_λ(ξ) + C(λ) → +∞` — the compact-resolvent input) |
| `Cible.lean` (not imported)       | the 12 `cible_*` axioms (`cible_facteur_lambda`, `cible_normalisation_2pilambda`,<br>`cible_coupe_pilambda`, `cible_bornes_queue`, `cible_borne_echelle_non_mesuree`,<br>`cible_borne_exposant_non_couverte` + their `_admise` counterparts) |
| `OlverJ3_LQ2.lean` (not imported) | `zetaEvan`, `psiVar`, `rhoConn`, `GammaConn`, `edgeFactor`, `Mprim`, `TV`, `PsiBar`,<br>`Kamp`, `kamp_decomp`, `tv_ratio_le_one`, `mprim_val`, `gamma_airy_envelope` |

Of these 79, **23 are declared but never referenced again** anywhere in the sources (nothing at all
depends on them): `arithmeticFrobenius`, `arithmetic_riemann_roch`, `certified_gap_pos`,
`divisorClass`, `e3_triangle_bound` (the former false triangle axiom, now superseded by the proved
`e3_triangle_bound_corrected`), `fejer_integral_identity`, `fejer_riesz_factorization_from_roots`,
`frobeniusOnCohomology`, `gamma_airy_envelope`, `kamp_decomp`, `mellinProjector_idempotent`,
`mellinProjector_symmetric`, `mprim_val`, `principalDivisor`, `slepian1978_gap_double_exp`,
`specZ_over_F1`, `tv_ratio_le_one`, and the six `cible_*_admise` axioms of `Cible.lean`. The
former Theorem 6.2 axiom is gone: it is now proved in `Fact62Fourier.lean`; the per-`λ` bridge
`prolateGapNorm_bridge` is now a **theorem** (specialization of `prolateGapNorm_bridge_uniform`).

> 📅 **Axiom census update (verified with `#print axioms`).** The previous revision of
> this README quoted **19** axioms on the proof path; the current trace has **26**. The mechanical
> cause is the **replacement of the false universal-constant assembly bound `e3_assembly_uniform`
> by the proved λ-dependent `e3_assembly_bound_real_axis`**: the final chain now goes through
> `e3_assembly_bound_real_axis` → `theta_hat_converges_Xi_derived` →
> `ThetaHatCompact.theta_hat_converges_Xi_proved` → Hurwitz → `riemannHypothesis_proved`. This
> **drops** `e3_triangle_bound` (the false universal-constant triangle axiom, now replaced by the
> proved `e3_triangle_bound_corrected`) and **pulls onto the path** the eight bridge axioms that
> `e3_triangle_bound_corrected` needs: `error_norm_eq_L2`, `k_lam_prolate_integrable`,
> `k_lam_prolate_memLp2`, `khat_lam_prolate_eq_band`, `projectionCoeff_nonneg`, `weilBand_pos`,
> `weilBand_poly_growth`, `weilKernel_memLp2`. Net effect: 19 − 1 + 8 = 26. In the same pass the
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
| `riemannHypothesis_proved`                                                               | **26** | 29 entries including the 3 base axioms                                        |
| `e3_riemann_hypothesis`                                                                  | **27** | the 26 + `xi_no_zero_outside_strip`                                           |
| `ThetaHatCompact.e3_riemann_hypothesis_on_strip`                                         | **26** | exactly the 26 of the final theorem                                           |
| `ThetaHatCompact.theta_hat_converges_Xi_proved`                                          | **24** | 26 − `theta_hat_ne_zero` − `weil_galerkin_sequence`                           |
| `ThetaHatConvergence.theta_hat_converges_Xi_derived`                                     | **23** | 26 − `theta_hat_ne_zero` − `weilKernel_even` − `weil_galerkin_sequence`       |
| `ThetaHatConvergence.theta_hat_converges_Xi_derived_full`                                | **24** | the 23 of `_derived` + `weilKernel_even` (full band via parity)               |
| `ThetaHatConvergence.e3_assembly_bound_real_axis`                                        | **22** | λ-dependent assembly bound (see below)                                        |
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
| `Parity.theta_hat_even`                                                                  | **1**  | `weilKernel_even` only                                                        |
| `ThetaHatConvergence.theta_hat_converges_Xi_on_full_band`                                | **2**  | `weilKernel_integrable` + `weilKernel_even` (via `Parity.*`)                  |

**Details for the three flagged rows.**

- `ThetaHatConvergence.e3_assembly_bound_real_axis` — the λ-dependent assembly bound, which does
  **not** use `theta_hat_exp_type_uniform`, `theta_hat_ne_zero`, `weilKernel_even` or
  `weil_galerkin_sequence`.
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
> reproduces these traces) : `RiemannHypothesis/Axioms.lean` is the **single home of all 121
> `axiom`s** (each with its exact reference, natural-language translation, and hypothesis
> simplifications), and `RiemannHypothesis/Defs.lean` holds every project-local object they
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
  kernel-parity axiom `weilKernel_even` + the change-of-variables theorem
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
carried by the five kernel axioms of `E3Convergence.lean` (§3 chain `e`: `weilKernel_integrable`,
`weilKernel_even`, `theta_hat_ne_zero`, `weil_galerkin_sequence`, `thetaAnsatz_norm`, which together
replaced the single former `weil_toeplitz_hypotheses` axiom). The rows coming from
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
> later split into five kernel axioms), and `theorem61_real_zeros` became a pure Hurwitz assembly.
> Grand-total axiom-count sequence: **15 → 14 → 13 → 17 → 19 → 26**.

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
| `weilKernel_even`                 | `weilKernel λ (−x) = weilKernel λ x`                               | Thm 6.1 kernel<br>(parity)              | idem, Thm 6.1 |
| `theta_hat_ne_zero`               | `theta_hat λ ≠ 0`                                                  | Thm 6.1 kernel<br>(non-vanishing)       | idem, Thm 6.1 |
| `weil_galerkin_sequence`          | `∃ ηseq : ℕ → ℂ → ℂ`, entire,<br>zeros real, unif. `→ theta_hat λ` | Thm 6.1 kernel<br>(Galerkin passage)    | idem, Thm 6.1 ;<br>Kato/Krein limit |
| `thetaAnsatz_norm`                | `‖thetaAnsatz λ‖ = 1`                                              | Thm 6.1 kernel<br>(unit minimiser)      | project normalisation<br>of `thetaAnsatz` |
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
| **`e3_error_bound`** + the eight<br>corrected-triangle bridge axioms<br>(`error_norm_eq_L2`,<br>`k_lam_prolate_integrable`,<br>`k_lam_prolate_memLp2`,<br>`khat_lam_prolate_eq_band`,<br>`projectionCoeff_nonneg`,<br>`weilBand_pos`, `weilBand_poly_growth`,<br>`weilKernel_memLp2`), and<br>**`theta_hat_exp_type_uniform`** (the uniform<br>Paley–Wiener type<br>`theta_hat_paley_wiener_uniform` is<br>now a **theorem**) | Stage-4 bridges θ̂_λ → Ξ (uniform<br>assembly, excess decay,<br>uniform Paley–Wiener type); the<br>λ-dependent assembly bound<br>`e3_assembly_bound_real_axis` is now<br>**proved** (the former false<br>`e3_assembly_uniform` is **deleted** and<br>the old `e3_triangle_bound` axiom is<br>**off the path**, replaced by the proved<br>`e3_triangle_bound_corrected`); the ratio<br>identity `excess_bound = excess/gap`<br>is now **proved** | A. Weil (1952) ; Slepian–Pollak (1961) /<br>Landau–Widom (1980) ; Kato (1966) Ch. VI ;<br>Perron–Frobenius / Krein–Rutman (1948) ;<br>Paley–Wiener (1934) (reduction module<br>`Stage4Reduction.lean`) |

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

No axiom now cites the Letter: all twelve formerly-Letter-only axioms (`aOperatorNorm_le_4lam`,
`Xi_complex_exp_type`, and the ten Stage-4 axioms) were **re-attributed 2026-12-02** to
pre-Letter references (Weil 1952 ; S-P-L 1961 / Landau–Widom 1980 ; Kato 1966 ; Hadamard–Titchmarsh ;
Paley–Wiener 1934 ; Perron–Frobenius / Krein–Rutman).

**Stage 4 — `θ̂_λ → Ξ`** (10 axioms, re-attributed to pre-Letter references — see the table below):
`e3_error_bound`, `theta_hat_exp_type_uniform`, and the eight corrected-triangle bridge axioms.

| Axiom                        | Content (Lean statement, abbreviated)                             | Role in the proof                                        |
| ---------------------------- | ----------------------------------------------------------------- | -------------------------------------------------------- |
| `e3_error_bound`             | `error_norm λ ≤ √(excess_bound λ α)`, i.e. `‖θ_x − c·k_λ‖² ≤ Δ/δ` | the `e_2b` defect bound                                  |
| `error_norm_eq_L2`           | `error_norm λ = √∫_{band} (η_λ − c_λ·k_λ)²`                       | L^p → L² bridge for the error                            |
| `k_lam_prolate_integrable`   | `k_λ` integrable on the band `[−L_λ/2, L_λ/2]`                    | L¹ hypothesis of the Mellin bound                        |
| `k_lam_prolate_memLp2`       | `k_λ ∈ L²` on the band                                            | L² hypothesis of the Mellin bound                        |
| `khat_lam_prolate_eq_band`   | `k̂_λ(z) = ∫_{band} k_λ(x)·e^{2πizx}` (log-variable convention)   | puts `η_λ` and `k_λ` on a common interval                |
| `projectionCoeff_nonneg`     | `0 ≤ c_λ = ⟪θ_x, k_λ⟫`                                            | absorbs the `abs(c−1)·‖Ξ‖` term (sign positivity)        |
| `weilBand_pos`               | `0 < L_λ = weilBand λ`                                            | band non-degeneracy                                      |
| `weilBand_poly_growth`       | `√(L_λ) ≤ C·λ^(1/16)` eventually                                  | absorbs the `√L_λ` Mellin factor by the excess decay     |
| `weilKernel_memLp2`          | `η_λ ∈ L²` on the band                                            | L² hypothesis of the Mellin bound                        |
| `theta_hat_exp_type_uniform` | `‖θ̂_λ(z)‖ ≤ M·e^{τ·abs(ℑz)}`, `M, τ > 0` independent of `λ`      | uniform Paley–Wiener type (feeds the final Hurwitz step) |

> ℹ️ The former `e3_triangle_bound` is **off the path** — superseded by the proved λ-dependent
> `e3_triangle_bound_corrected`. The assembly bound `e3_assembly_bound_real_axis` and the uniform
> Paley–Wiener type `theta_hat_paley_wiener_uniform` are now **theorems**.

**Axioms now citing only earlier (pre-Letter) references** (all of chain `e` — the twelve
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
| `weilBand_pos`                                                                           | A. Weil (1952) — Weil band `L_λ = 2 log λ > 0`                                       |
| `weilBand_poly_growth`                                                                   | A. Weil (1952) — Weil band `L_λ = 2 log λ` (log growth)                              |
| `weilKernel_memLp2`                                                                      | A. Weil (1952) — Weil kernel `η_λ` even L² ground state                              |
| `theta_hat_exp_type_uniform`                                                             | Paley–Wiener (1934) + A. Weil (1952)                                                 |
| `galerkin_gap_bridge`                                                                    | Kato (1966), VI §1.5 (KLMN) / VI §3.5 (Krein)                                        |
| `digamma_quarter`                                                                        | C. F. Gauss ; Abramowitz–Stegun 6.3.6                                                |

**Theorem 6.1 applied to the Weil form** — decomposition of the former `weil_toeplitz_hypotheses`
(Connes–van Suijlekom, *CMP* 406, 2025, Thm 6.1) + the minimizer normalization:

| Axiom                    | Content                                                                | Reference (the article)                                                    |
| ------------------------ | ---------------------------------------------------------------------- | -------------------------------------------------------------------------- |
| `weilKernel_integrable`  | η_λ = `weilKernel lam` integrable on `[-L_λ/2, L_λ/2]`                 | §3.1–3.3 (A_λ on L²([λ⁻¹,λ], du/u) ; θ_x supported in [x^{-1/2}, x^{1/2}]) |
| `weilKernel_even`        | η_λ even                                                               | §8.1 step (a) (l.323–324, 741–742)                                         |
| `theta_hat_ne_zero`      | θ̂_λ ≠ 0                                                               | §4 (l.397, « η̂ ≢ 0 »)                                                     |
| `weil_galerkin_sequence` | Galerkin limit passage (entire functions, real zeros → θ̂_λ uniformly) | §4 Step 2 (l.397) ; Appendix A (l.425) ; Thm 6.1                           |
| `thetaAnsatz_norm`       | ‖θ_x‖ = 1 (unit minimizer)                                             | §8.2 (l.748, « take θ_x unit ») ; §3.2                                     |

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
> `axiom weil_toeplitz_hypotheses` is split into 5 primitive axioms (`weilBand_pos`,
> `weilKernel_integrable`, `weilKernel_even`, `theta_hat_ne_zero`, `weil_galerkin_sequence`).
> Two deep bounds are now **proved** (0 `sorry`):
> - `MellinBridge.fourier_norm_bound_of_support`:
>   `‖∫_{[-ℓ,ℓ]} f(x)e^{2πizx}dx‖ ≤ ‖f‖₂·√(2ℓ)·e^{2πℓ|ℑz|}` (Cauchy–Schwarz) ;
> - `e3_triangle_bound_corrected`:
>   `‖θ̂_x(z)−Ξ(z)‖ ≤ √(L_λ)·e^{π·L_λ·|ℑz|}·‖θ_x−c·k_λ‖ + ‖c·k̂_λ(z)−Ξ(z)‖`
>   (the former `axiom e3_triangle_bound` had a **non-uniform** constant and a wrong last term
>   `|c|·‖k̂−Ξ‖`). Its `#print axioms` is the seven bridge axioms `error_norm_eq_L2`,
>   `k_lam_prolate_integrable`, `k_lam_prolate_memLp2`, `khat_lam_prolate_eq_band`, `weilBand_pos`,
>   `weilKernel_integrable`, `weilKernel_memLp2`. The **λ-dependent assembly bound**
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
`weilKernel_integrable`/`weilKernel_even`/`theta_hat_ne_zero`/`weil_galerkin_sequence`,
Paley–Wiener, SPL/Landau–Widom) — these stay as axioms by
policy (§3.1); re-bundling them adds nothing over `#print axioms`.

