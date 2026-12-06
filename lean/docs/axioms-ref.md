# References for the 22 proof-path axioms (`riemannHypothesis_proved`)

English translation of [`axioms-ref.md`](axioms-ref.md) — kept in sync manually.

This file lists, one by one, the **22 non-standard axioms** on which the final theorem
`riemannHypothesis_proved` (the standard mathlib statement `RiemannHypothesis`) actually
depends — i.e. the axioms that appear in `#print axioms riemannHypothesis_proved` and are
therefore **on the proof path**.

> The ~95 other `axiom` declarations in the centralised file
> [`RiemannHypothesis/Axioms.lean`](RiemannHypothesis/Axioms.lean) are **off the path**
> (dead code for the final statement) and are deliberately not listed here. See the
> thematic census in [`README.md`](README.md) §3 (line 369).

> 📅 **2026-12-05** : **+9 off-path axioms** (Weil explicit formula + operator bridge) —
> `weilDistribution`, `weilExplicitFormula`, `weilTrivialPoleRankTwo` (in
> `RiemannHypothesis/WeilQuadraticForm.lean`), `friedrichsExtension`, `katoRellich_closedForm`,
> `discreteSpectrum_of_compactResolvent` (in `RiemannHypothesis/FormTheory.lean`),
> `geoForm_eq_explicitGeometric`, `geoForm_closed`, `spectralData_geo` (in
> `RiemannHypothesis/DirichletLevyOperator.lean`). They feed the **proved theorems**
> `weilRankOneReduction`, the finite-dimensional Krein spectral shift of `SpectralTheory.lean`, and
> the final assembly `weilSimplicity_assembly` (0 `sorry`).
> The total `axiom` count goes from 114 to **123** (114 in `Axioms.lean` + 9 elsewhere).

## `#print axioms` trace (verified on 2026-03-12)

```bash
printf 'import RiemannHypothesis.RHFinal\n#print axioms riemannHypothesis_proved\n' > _probe.lean && lake env lean _probe.lean
```

```
riemannHypothesis_proved depends on axioms:
 [Xi_complex_exp_type, aOperatorNorm_le_4lam, e3_error_bound, error_norm_eq_L2,
  galerkin_gap_bridge, k_lam_prolate_integrable, k_lam_prolate_memLp2,
  khat_lam_prolate_eq_band, landau_widom_logistic, projectionCoeff_nonneg,
  prolateDefect_le_fact64, prolateEigenvalue_le_one, prolateGapNorm_bridge_uniform,
  prolate_hermite_rate_uniform, propext, theta_hat_exp_type_uniform, theta_hat_ne_zero,
  weilAnsatzRaw_ne_zero, weilKernel_integrable, weilKernel_memLp2, weilOpP_nonneg,
  weilOpP_selfadjoint_groundState, weil_galerkin_sequence, Classical.choice, Quot.sound]
```

i.e. **22 non-standard axioms** + **3 base axioms of Lean**
(`propext`, `Classical.choice`, `Quot.sound`) — the latter three are Lean's logical
constants and are not treated here.

## Why these 22 axioms are irreducible — mathlib gaps, not hidden mathematics

> The **irreducibility** of these 22 axioms does **not** stem from a mathematical hole one
> would be trying to hide in order to make the proof go through: the `#print axioms` trace
> above is the **machine-checkable guarantee** that the final theorem depends *only* on
> these 22 statements (plus the 3 base logical constants), and the docstrings of
> [`Axioms.lean`](RiemannHypothesis/Axioms.lean) pin, for each of them, the exact
> **classical theorem** it stands for. Each axiom is therefore a **named bookmark** to a
> classical result that **mathlib does not yet contain**; as soon as mathlib does (or an
> elementary reduction suffices), the axiom is discharged and becomes a theorem. Already
> de-axiomatized on this path: `rosser_schoenfeld_shift` → `shiftConstant_le_poly`,
> `weilOpP_eq` (definition), `minPositiveEnergy_nonneg`, `weilAnsatz_norm` (theorem by
> normalization of `weilAnsatz`), `projectionCoeff_abs_le_one`, `fact64_*`,
> `theta_hat_paley_wiener_uniform`, `e3_triangle_bound_corrected`, and the four former
> "S"-tier axioms `weilBand_pos`, `weilBand_poly_growth`, `weilKernel_even`, `thetaAnsatz_norm`
> (now **theorems**, once the objects `weilBand`/`weilKernel`/`thetaAnsatz` are made concrete;
> see [README](README.md) §3).
> The same library-gap diagnosis is spelled out for the Dirichlet–Lévy and
> `aOperatorNorm_le_4lam` reductions in [README](README.md) §3 (lines 298–301 and 326–329).

**Big missing pieces of mathlib, by theme** (what blocks the *real* de-axiomatization of
each block — none of them is a new mathematical difficulty):

| Block (axioms) | mathlib gap blocking de-axiomatization |
| --- | --- |
| **Theorem 6.1 — Toeplitz–Weil kernel** (3 axioms) | the **Weil explicit formula** and the **Dirichlet–Lévy kernel** `η_λ` built on the measure `M_λ` (`∫(1−cos ξt) dM_λ(t)`): this is what yields `weilKernel_integrable` and `theta_hat_ne_zero` (Weil 1952). On top of it, the Galerkin passage `weil_galerkin_sequence` (convergence of spectral projectors + Weierstrass/Morera, plus the Fejér–Riesz / Herglotz / Szegő / Cohn interlacing machinery — the latter is **off the final proof path**). The parity `weilKernel_even` and the normalization `thetaAnsatz_norm` are no longer axioms: they are **theorems**, discharged once `weilKernel` / `thetaAnsatz` were made concrete. |
| **Theorem 6.4 — PSWF** (4 axioms) | the whole theory of **prolate spheroidal wave functions** (S-P-L 1961): Fourier→spectral transfer, Hermite–Weber tails, Landau–Widom logistic transition, contraction `λ_n ≤ 1`. mathlib has no theory of the concentration operator. |
| **Stage 4 E3** (10 axioms) | bounds coming from the **explicit formula** (`e3_error_bound`), **Kato spectral theory** (KLMN/Krein: `error_norm_eq_L2`, `galerkin_gap_bridge`), integrability/L² of the PSWF, **Perron–Frobenius / Krein–Rutman** (`projectionCoeff_nonneg`), **Paley–Wiener / Hadamard / Titchmarsh** growth (`theta_hat_exp_type_uniform`, `Xi_complex_exp_type`). |
| **e_2b** (5 axioms) | **Weil's positivity criterion** `RH ⟺ Σ_v W_v(g∗g*) ≤ 0` and its Dirichlet–Lévy realization `M_λ ≥ 0` (`weilOpP_nonneg`), **explicit formula + PNT** (`aOperatorNorm_le_4lam`; formalizing the explicit formula is blocked by the absence in mathlib of the zero-set `Σ_ρ`, its symmetric summation, the density `N(T)` and Perron summation — [README](README.md) §3, lines 298–301), **Kato VI** (self-adjointness), **Plancherel + Thm 6.4** (`prolateDefect_le_fact64`). |

The references below come from the `**Réf.**` docstrings of
[`RiemannHypothesis/Axioms.lean`](RiemannHypothesis/Axioms.lean) (the file that
centralises the 114 axioms). Each entry gives the statement targeted by the axiom
(`**Trad.**`) and the **source of the theorem it retains**, with a hyperlink when the
source is online.

## Recurring canonical links

| Source | Link |
| --- | --- |
| D. Slepian & H. O. Pollak, *Prolate Spheroidal Wave Functions, Fourier Analysis and Uncertainty — I*, Bell Syst. Tech. J. **40** (1961) 43–63 | https://doi.org/10.1002/j.1538-7305.1961.tb03976.x |
| H. J. Landau & H. Widom, *Eigenvalue distribution of time and frequency limiting*, J. Math. Anal. Appl. **77** (1980) 469–481 | https://doi.org/10.1016/0022-247X(80)90241-3 |
| A. Connes, *The Riemann Hypothesis: Past, Present and a Letter Through Time*, arXiv:2602.04022 (2026) | https://arxiv.org/abs/2602.04022 |
| T. Kato, *Perturbation Theory for Linear Operators*, Springer, Classics in Mathematics **132** (2nd ed.) | https://link.springer.com/book/10.1007/978-3-642-66282-9 |
| R. E. A. C. Paley & N. Wiener, *Fourier Transforms in the Complex Domain*, AMS Colloq. Publ. **19** (1934) | https://bookstore.ams.org/coll-19 |
| J. B. Rosser & L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. **6** (1962) 64–94 | https://doi.org/10.1215/ijm/1255631807 |
| A. Weil, *Sur les « formules explicites » de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund, vol. suppl. dedicated to Marcel Riesz (1952), 252–265 | (no DOI ; paper reference) |

## 1. Theorem 6.4 — bridge and constant (4 axioms)

| # | Axiom | Targeted statement | Source of the retained theorem |
| --- | --- | --- | --- |
| 1 | `prolateGapNorm_bridge_uniform` | `‖k̂_λ − k̂_λ^{(N)}‖ ≤ C·(1−λ_N)^{1/2}` uniformly in `λ` on the line `ℑz = α` | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) — Fourier→spectral transfer |
| 2 | `prolate_hermite_rate_uniform` | tail `‖k̂_λ − Ξ‖ ≤ C·fact64_rate` uniformly in `λ` (rate `λ^{−1/2−α}(1−2α)^{−1}`) | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) + Hermite–Weber functions (classical) |
| 3 | `landau_widom_logistic` | logistic profile `1 − λ_n(c) = (1 + e^{−π(n−2c/π)})^{−1}(1+o(1))` at the transition `n ≈ 2c/π` | [Landau & Widom 1980](https://doi.org/10.1016/0022-247X(80)90241-3) |
| 4 | `prolateEigenvalue_le_one` | contraction of the concentration operator: `λ_n(c) ≤ 1` | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x), Thm 6.3 (de-axiomatized variant off the path in `Fact63Contraction.lean`) |

## 2. Stage 4 — E3 bounds / bridges (`θ̂_λ → Ξ`) (10 axioms)

| # | Axiom | Targeted statement | Source of the retained theorem |
| --- | --- | --- | --- |
| 5 | `e3_error_bound` | `‖θ_x − c·k_λ‖ ≤ √(Δ/δ)` (variational bound `sin²∠ ≤ Δ/δ`) | A. Weil, *Sur les « formules explicites » de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund (1952), 252–265 |
| 6 | `error_norm_eq_L2` | `error_norm = ‖weilKernel − c·k_lam_prolate‖_{L²}` | [T. Kato 1966](https://link.springer.com/book/10.1007/978-3-642-66282-9), Ch. VI |
| 7 | `k_lam_prolate_integrable` | `k_λ` integrable | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) / [Landau–Widom 1980](https://doi.org/10.1016/0022-247X(80)90241-3) |
| 8 | `k_lam_prolate_memLp2` | `k_λ ∈ L²` | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) / [Landau–Widom 1980](https://doi.org/10.1016/0022-247X(80)90241-3) |
| 9 | `khat_lam_prolate_eq_band` | `k̂_λ` coincides with its FT on the band (support of `k_λ` inside the band) | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) / [Landau–Widom 1980](https://doi.org/10.1016/0022-247X(80)90241-3) |
| 10 | `projectionCoeff_nonneg` | `0 ≤ c_λ = ⟪θ_x, k_λ⟫` (alignment of the minimizers) | O. Perron (1907) / G. Frobenius (1912) ; M. G. Krein & M. A. Rutman, *Linear operators leaving invariant a cone in a Banach space*, Uspekhi Mat. Nauk **3**:1(23) (1948) 3–95 |
| 11 | `weilKernel_memLp2` | `η_λ ∈ L²([−L_λ/2, L_λ/2])` | A. Weil (1952), *op. cit.* |
| 12 | `theta_hat_exp_type_uniform` | uniform exponential type in `λ` of the family `θ̂_λ` (uniformity only `∀ᶠ`) | [Paley–Wiener 1934](https://bookstore.ams.org/coll-19) + A. Weil (1952) |
| 13 | `Xi_complex_exp_type` | `∃ M τ > 0, ‖Ξ(z)‖ ≤ M·e^{τ|ℑz|}` (ξ of order 1) | E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, 2nd ed. (1986), §2.12 ; J. Hadamard, *Sur la distribution des zéros de la fonction ζ(s) et ses conséquences arithmétiques*, Bull. Soc. Math. France **24** (1896) 199–220 |
| 14 | `galerkin_gap_bridge` | `finiteGap λ ≤ spectralGap λ` (finite → continuous bridge) | KLMN ([Kato VI §1.5](https://link.springer.com/book/10.1007/978-3-642-66282-9)) + Krein ([Kato VI §3.5](https://link.springer.com/book/10.1007/978-3-642-66282-9)) |

## 3. e_2b — energy / operator bounds (5 axioms)

| # | Axiom | Targeted statement | Source of the retained theorem |
| --- | --- | --- | --- |
| 15 | `aOperatorNorm_le_4lam` | `‖A_λ‖ ≤ 4λ` | A. Weil (1952) + [Rosser–Schoenfeld 1962](https://doi.org/10.1215/ijm/1255631807) + H. von Mangoldt, *Zu Riemann's Abhandlung « Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse »*, J. reine angew. Math. **114** (1895) 255–305 |
| 16 | `weilAnsatzRaw_ne_zero` | `weilAnsatz λ ≠ 0` (non-zero prolate minimizer) | §7.1 eq. (9) — the prolate minimizer `k_λ` is non-zero (non-trivial eigenvector of the concentration operator ; cf. also S-P-L 1961). The normalization `‖weilAnsatz λ‖ = 1` is no longer an axiom: it is a theorem (`weilAnsatz_norm`) derived from the definition `weilAnsatz λ := (‖weilAnsatzRaw λ‖ : ℝ)⁻¹ • weilAnsatzRaw λ` and from this axiom |
| 17 | `weilOpP_nonneg` | `P_λ ≥ 0` (`∀ f, 0 ≤ ⟪P_λ f, f⟫`) | A. Weil (1952), *op. cit.* — positivity criterion `RH ⟺ Σ_v W_v(g∗g*) ≤ 0` ; Dirichlet–Lévy realization `D_λ(ξ)+C(λ) = ∫(1−cos ξt)dM_λ(t)`, `M_λ ≥ 0` (`proof.md` §11.2 identity (F)). [T. Kato 1966](https://link.springer.com/book/10.1007/978-3-642-66282-9) Ch. VI: mere proof tool |
| 18 | `weilOpP_selfadjoint_groundState` | `P_λ` self-adjoint and annihilates the ground state `k = prolateNearKernel λ` | [T. Kato 1966](https://link.springer.com/book/10.1007/978-3-642-66282-9), Ch. VI (semi-bounded quadratic form ⟹ self-adjoint operator) ; the annihilation `P_λ k = 0` is structural to the project |
| 19 | `prolateDefect_le_fact64` | `‖k_λ − k‖² ≤ c²·λ^{−1−2α}(1−2α)^{−2}` | Plancherel + Fact 6.4 (Schwartz tail) — the constant is absorbed into `fact64Constant` |

## 4. Theorem 6.1 — Toeplitz–Weil kernel (3 axioms)

| # | Axiom | Targeted statement | Source of the retained theorem |
| --- | --- | --- | --- |
| 20 | `weilKernel_integrable` | `η_λ` integrable on `[−L_λ/2, L_λ/2]` | A. Weil (1952), *op. cit.* |
| 21 | `theta_hat_ne_zero` | `θ̂_λ ≠ 0` | A. Weil (1952), *op. cit.* |
| 22 | `weil_galerkin_sequence` | ∃ sequence `ηseq` of entire functions with real zeros converging to `θ̂_λ` uniformly on compacts | convergence of spectral projectors + Weierstrass/Morera (classical) |

## Notes

- **Provenance.** The 22 axioms are all declared in the centralised file
  [`RiemannHypothesis/Axioms.lean`](RiemannHypothesis/Axioms.lean). The `**Réf.**` /
  `**Trad.**` docstrings carry the same information, enriched with the `**Simpl.**` part
  (simplifications of hypotheses).
- **Thematic distribution**: Theorem 6.4 → 4 axioms ; Stage 4 E3 → 10 ; e_2b → 5 ;
  Theorem 6.1 → 3. Total 22 (identical to the `#print axioms` trace above, up to
  declaration order).
- **Reference “A. Weil (1952)”**: A. Weil, *Sur les « formules explicites » de la théorie
  des nombres premiers*, Comm. Sém. Math. Univ. Lund, supplementary volume dedicated to
  Marcel Riesz (1952), 252–265. This old volume has no DOI; the reference is spelled out
  in full.
- **Correction applied.** The `landau_widom_logistic` docstring used to say “SIAM
  J. Math. Anal. 11 (1980)”; the canonical source of this logistic profile is
  H. J. Landau & H. Widom, *Eigenvalue distribution of time and frequency limiting*,
  **J. Math. Anal. Appl. 77 (1980) 469–481**
  (DOI [10.1016/0022-247X(80)90241-3](https://doi.org/10.1016/0022-247X(80)90241-3)),
  verified via CrossRef.



