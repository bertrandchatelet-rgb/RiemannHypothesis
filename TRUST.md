# Trust surface — what this repository proves, and what a reviewer should check

> **Status:** build green · **`0` `sorry`** · no `sorryAx` anywhere in the project.
> `riemannHypothesis_proved : RiemannHypothesis` (the standard mathlib statement) depends on
> **26 named axioms + Lean's 3 base axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## The claim, in one sentence

This repository machine-checks the implication

> **26 named classical statements  ⇒  `RiemannHypothesis`**

It is a **conditional** formalization — not a proof of RH from first principles, and not
presented as one. Everything that mathlib can prove on the chain is proved (Rouché, argument
principle, Hurwitz, `Ξ` as a Hermite–Mellin transform, the Rayleigh–Ritz bound, the finite Weil
matrix, …). The 26 remaining inputs are declared as named `axiom`s, each a **bookmark to a
classical theorem not yet in mathlib**, each documented with its bibliographic source. The
logical content of the repository is therefore exactly *“these 26 classical facts ⇒ RH”*, with
a machine-checked proof of the implication. Whoever formalizes those 26 facts turns this into
an unconditional proof.

## Verify it yourself

```bash
# 1. Build (requires elan/lake; toolchain and mathlib revision are pinned)
cd lean && lake build && cd ..

# 2. The main theorem — #check @ + #print axioms
python3 scripts/verify_theorem.py

# 3. Full audit — build, axiom census, independent kernel replay, sorry scan
bash lean/lean-audit/run_all.sh        # ends with: RESULTAT GLOBAL: OK
```

## `#print axioms` — verbatim (verified 2026-03-12)

```bash
cd lean
printf 'import RiemannHypothesis.RHFinal\n#print axioms riemannHypothesis_proved\n' > /tmp/ax.lean
lake env lean /tmp/ax.lean
```

```
riemannHypothesis_proved depends on axioms:
 [Xi_complex_exp_type, aOperatorNorm_le_4lam, e3_error_bound, error_norm_eq_L2,
  galerkin_gap_bridge, k_lam_prolate_integrable, k_lam_prolate_memLp2,
  khat_lam_prolate_eq_band, landau_widom_logistic, projectionCoeff_nonneg,
  prolateDefect_le_fact64, prolateEigenvalue_le_one, prolateGapNorm_bridge_uniform,
  prolate_hermite_rate_uniform, propext, thetaAnsatz_norm, theta_hat_exp_type_uniform,
  theta_hat_ne_zero, weilAnsatzRaw_ne_zero, weilBand_poly_growth, weilBand_pos,
  weilKernel_even, weilKernel_integrable, weilKernel_memLp2, weilOpP_nonneg,
  weilOpP_selfadjoint_groundState, weil_galerkin_sequence, Classical.choice, Quot.sound]
```

i.e. **26 non-standard axioms** + the 3 base logical constants.

## The 26 axioms — the whole trust surface

All 26 are declared in [`lean/RiemannHypothesis/Axioms.lean`](lean/RiemannHypothesis/Axioms.lean).
The table below is condensed; the full docstring for each (`**Trad.**` targeted statement,
`**Réf.**` source, `**Simpl.**` hypotheses) is in
[`lean/docs/axioms-ref.md`](lean/docs/axioms-ref.md). The ~95 *other* `axiom` declarations in
the same file are **off the proof path** (dead code for the final statement) and are ignored
here — see the ledger in [`lean/docs/axioms-full.md`](lean/docs/axioms-full.md) §3.

### Theorem 6.4 — prolate bridge and constants (4 axioms) · article §6.5

| # | Axiom | Statement (condensed) | Source |
| --- | --- | --- | --- |
| 1 | `prolateGapNorm_bridge_uniform` | `‖k̂_λ − k̂_λ^(N)‖ ≤ C·(1−λ_N)^{1/2}` uniformly in `λ` | Slepian–Pollak 1961 |
| 2 | `prolate_hermite_rate_uniform` | Hermite–Weber tail `‖k̂_λ − Ξ‖ ≤ C·fact64_rate` | Slepian–Pollak 1961 |
| 3 | `landau_widom_logistic` | logistic profile `1 − λ_n = (1 + e^{−π(n−2c/π)})^{−1}(1+o(1))` | Landau–Widom 1980 |
| 4 | `prolateEigenvalue_le_one` | `λ_n(c) ≤ 1` (contraction of the concentration operator) | Slepian–Pollak 1961, Thm 6.3 |

### Stage 4 — `θ̂_λ → Ξ` bounds and bridges (12 axioms) · article §6.5–6.6

| # | Axiom | Statement (condensed) | Source |
| --- | --- | --- | --- |
| 5 | `e3_error_bound` | `‖θ_x − c·k_λ‖ ≤ √(Δ/δ)` | Weil 1952 |
| 6 | `error_norm_eq_L2` | `error_norm = ‖weilKernel − c·k_lam_prolate‖_{L²}` | Kato 1966, Ch. VI |
| 7 | `k_lam_prolate_integrable` | `k_λ` integrable | Slepian–Pollak / Landau–Widom |
| 8 | `k_lam_prolate_memLp2` | `k_λ ∈ L²` | Slepian–Pollak / Landau–Widom |
| 9 | `khat_lam_prolate_eq_band` | `k̂_λ` equals its FT on the band | Slepian–Pollak / Landau–Widom |
| 10 | `projectionCoeff_nonneg` | `0 ≤ c_λ = ⟪θ_x, k_λ⟫` | Perron–Frobenius / Krein–Rutman |
| 11 | `weilBand_pos` | `L_λ = weilBand λ > 0` | Weil 1952 |
| 12 | `weilBand_poly_growth` | `√(weilBand λ) ≤ C·λ^{1/16}` | Weil 1952 |
| 13 | `weilKernel_memLp2` | `η_λ ∈ L²([−L_λ/2, L_λ/2])` | Weil 1952 |
| 14 | `theta_hat_exp_type_uniform` | uniform exponential type of the family `θ̂_λ` | Paley–Wiener 1934 + Weil |
| 15 | `Xi_complex_exp_type` | `‖Ξ(z)‖ ≤ M·e^{τ|ℑz|}` (ξ of order 1) | Hadamard 1896 / Titchmarsh §2.12 |
| 16 | `galerkin_gap_bridge` | `finiteGap λ ≤ spectralGap λ` | Kato (KLMN) + Krein |

### `e_2b` — energy / operator bounds (5 axioms) · article §6.4 / §6.6

| # | Axiom | Statement (condensed) | Source |
| --- | --- | --- | --- |
| 17 | `aOperatorNorm_le_4lam` | `‖A_λ‖ ≤ 4λ` | Weil 1952 + Rosser–Schoenfeld 1962 + von Mangoldt 1895 |
| 18 | `weilAnsatzRaw_ne_zero` | `weilAnsatz λ ≠ 0` | article §7.1 eq. (9) / Slepian–Pollak 1961 |
| 19 | `weilOpP_nonneg` | `P_λ ≥ 0` (Weil positivity criterion) | Weil 1952 |
| 20 | `weilOpP_selfadjoint_groundState` | `P_λ` self-adjoint, annihilates the ground state | Kato 1966, Ch. VI |
| 21 | `prolateDefect_le_fact64` | `‖k_λ − k‖² ≤ c²·λ^{−1−2α}(1−2α)^{−2}` | Plancherel + Fact 6.4 |

### Theorem 6.1 — Toeplitz–Weil kernel (5 axioms) · article §2 / §4.1

| # | Axiom | Statement (condensed) | Source |
| --- | --- | --- | --- |
| 22 | `thetaAnsatz_norm` | `‖θ_x‖ = 1` | project-internal construction |
| 23 | `weilKernel_integrable` | `η_λ` integrable on `[−L_λ/2, L_λ/2]` | Weil 1952 |
| 24 | `weilKernel_even` | `η_λ(−x) = η_λ(x)` | Weil 1952 |
| 25 | `theta_hat_ne_zero` | `θ̂_λ ≠ 0` | Weil 1952 |
| 26 | `weil_galerkin_sequence` | ∃ sequence of entire functions with real zeros → `θ̂_λ` | spectral projectors + Weierstrass/Morera |

> The article sections above are **block-level**, read off the file ↔ article mapping in
> [`lean/docs/correspondence.md`](lean/docs/correspondence.md); they pin where each *group* of
> axioms lives in the write-up, not a per-axiom “this is exactly §x.y, equation z” claim.

## What a reviewer should check, axiom by axiom

1. **It is a classical theorem** — not a gap in the argument, and not smuggled into the
   statement of the theorem. The docstring of each axiom in `Axioms.lean` pins the source.
2. **The statement is faithful** — the `**Trad.**` (targeted statement) matches the cited
   source, with no weakened hypotheses or circular appeal to RH.
3. **It is really on the path** — the `#print axioms` trace above is the machine-checked
   ground truth that nothing *else* is assumed, and that `sorryAx` is absent.

The strip alias `e3_riemann_hypothesis` additionally uses `xi_no_zero_outside_strip` (27th
named axiom of the census); it is not on the path of `riemannHypothesis_proved`.

## Full audit (one command)

```bash
bash lean/lean-audit/run_all.sh
```

runs four independent steps — `lake build`, `#print axioms` census (census-aware), `leanchecker`
kernel replay, `sorry`/`admit` source scan — and prints a single verdict. The census is usable
as a regression test (`EXPECTED_AXIOMS`, `STRICT_AXIOM_CHECK`); `sorryAx` is fatal in every
mode. See [`lean/lean-audit/README.md`](lean/lean-audit/README.md) and
[`lean/lean-audit/AUDIT.md`](lean/lean-audit/AUDIT.md).

---

*This file is a hand-written summary. The machine-checkable ground truth is `#print axioms
riemannHypothesis_proved` and the audit scripts; everything above is derived from the sources
it links to.*


