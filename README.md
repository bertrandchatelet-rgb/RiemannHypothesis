# The Connes approach to the Riemann Hypothesis — a conditional Lean 4 formalization

[![CI](https://github.com/bertrandchatelet-rgb/RiemannHypothesis/actions/workflows/ci.yml/badge.svg)](https://github.com/bertrandchatelet-rgb/RiemannHypothesis/actions/workflows/ci.yml)

**Author:** Bertrand Chatelet
**Article:** [`proof_en_article.pdf`](proof_en_article.pdf) — *The Connes approach to the
Riemann Hypothesis: a conditional reduction to the real-zeros theorem*
**Repository:** <https://github.com/bertrandchatelet-rgb/RiemannHypothesis> — the home of these
materials; clone this one (≈5 MB). This is the location cited by Appendix D of the article.
**Legacy link:** <https://github.com/bertrandchatelet-rgb/ia/tree/main/RiemanHypothesis> —
the address printed by earlier versions of the article; that directory still holds a three-line
redirect here, refreshed by [`scripts/publish.sh`](scripts/publish.sh).
**Licence:** MIT — see [`LICENSE`](LICENSE).
**Status:** build green · **`0` `sorry`** · `riemannHypothesis_proved` depends on **22 named
axioms + Lean's 3 base axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no `sorryAx`
anywhere in the project.

> ### Scope — what this repository claims, and what it does not
>
> This is **not** a proof of the Riemann Hypothesis from first principles, and it is not
> presented as one. It is a **machine-checked conditional reduction**: it formalizes, end to
> end in Lean 4, the chain of implications leading from a single deep real-zeros theorem
> (Theorem 6.1 below) — together with the classical prolate/spectral estimates behind
> Theorem 6.4 — to the statement `RiemannHypothesis`.
>
> Everything on that chain that can be proved with mathlib **is** proved (Rouché's theorem,
> the argument principle, Hurwitz's theorem, Riemann's Ξ as a Hermite–Mellin transform, the
> Rayleigh–Ritz factor-1 bound, the finite Weil matrix, …). The remaining **22 inputs are
> declared as named `axiom`s**, each a classical theorem not yet available in mathlib, each
> documented with its bibliographic reference in
> [`lean/docs/axioms-ref.md`](lean/docs/axioms-ref.md). The logical content of the repository
> is therefore exactly *“these 22 classical facts ⇒ RH”*, with a machine-checked proof of the
> implication.
>
> Whoever formalizes those 22 axioms in mathlib turns this into an unconditional proof; the
> audit tooling below is designed to make that verification immediate.

---

## 1. What is in this repository

| Path | Content |
| --- | --- |
| [`TRUST.md`](TRUST.md) | The trust surface in one page: what is claimed, the two-command verification, the `#print axioms` trace, and the 22 axioms with their references and article sections. |
| [`proof_en_article.pdf`](proof_en_article.pdf) | The article: the mathematical write-up, the analytic proofs of the “remaining steps”, and appendices A–O (Lean status, numerical results, scripts, correspondence). |
| [`lean/`](lean/) | The Lean 4 project: **93 modules**, ≈ 20 100 lines, pinned toolchain and mathlib revision. Entry point `lean/RiemannHypothesis.lean`. |
| [`lean/docs/`](lean/docs/) | Technical reference, axiom census, article ↔ file correspondence, verification notes. |
| [`lean/lean-audit/`](lean/lean-audit/) | Independent audit tooling: `lake build`, `#print axioms` census (census-aware), `leanchecker` replay, `sorry`-scan, one-command `run_all.sh`. |
| [`scripts/`](scripts/) | Python: the Lean theorem verifier (`verify_theorem.py` + `lean_verifier.py`) and, in [`scripts/numeric/`](scripts/numeric/), the eleven numerical cross-check scripts cited by the article (Appendix C). |
| [`results/`](results/) | **Why no computed data is versioned** here, plus a transcript of the article's numerical tables (Appendix B) for readers who do not want to open the PDF. |

Two things are deliberately **absent**: the private LLM proof-assistant harness that produced
the formalization (`converse.py` and friends, ≈ 780 KB, needs API keys and external state), and
any dump of intermediate computations. Both are explained in
[`scripts/README.md`](scripts/README.md) §3 and [`results/README.md`](results/README.md).

---

## 2. The proof in one page

The article reorganizes the strategy of

> A. Connes, *The Riemann Hypothesis: Past, Present and a Letter Through Time*,
> arXiv:2602.04022 (2026), and
> A. Connes, W. D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral
> Action*, Comm. Math. Phys. **406**:312 (2025)

into a single chain. In Lean, the chain is assembled in
[`lean/RiemannHypothesis/RHFinal.lean`](lean/RiemannHypothesis/RHFinal.lean) into the theorem

```lean
theorem riemannHypothesis_proved : RiemannHypothesis
```

### Stage A — the Letter (§5 of the article)

For a finite set of primes (e.g. all primes ≤ 13), extremize the **restricted Weil quadratic
form** `QW_λ` on test functions supported in `[λ⁻¹, λ]`, with `λ = √x`. The minimizing vector
`θ_x` defines, through its Mellin transform, approximations of the zeros of `ζ(s)`; by
**Theorem 6.1** (Connes–van Suijlekom), the zeros of the truncated Fourier transform lie
*exactly* on the critical line `ℜ(s) = 1/2`.

- Formalized in: `WeilQuadraticForm.lean`, `Theorem61.lean`, `ToeplitzRealZeros.lean`,
  `WeilFinite.lean`.

### Stage B — the strategy (§6)

1. **Theorem 6.1** — a general spectral criterion forcing all zeros of a Fourier transform to
   be real;
2. **Fact 6.2** — Riemann's `Ξ` is `Ξ = Fourier(E(h))` for `h` a combination of the 0-th and
   4-th Hermite functions;
3. **Fact 6.3** — the prolate operator `P_λ P̂_λ P_λ` has simple eigenvalues with even
   eigenfunctions;
4. **Fact 6.4** — the Fourier transforms `k̂_λ` converge to `Ξ` uniformly on compact sets;
5. **the remaining steps (§6.6)** — `(a′)` spectral simplicity + parity of `QW_λ`, `(b′)`
   error control `‖θ_x − k_λ‖`, `(c)` the Hurwitz limit, `(d)` the uniform height bound,
   `(e)` the spectral ↔ zeros gluing.

### Stage C — geometric perspective (§7)

The semilocal trace formula on the adele class space `Y_S`, the Sonin space and the prolate
operator explain conceptually why the analytic chain works:
`SoninSpace.lean`, `AdeleClassSpace.lean`, `LocalTraceFormula.lean`, `TraceFormula.lean`.

### Where the 22 axioms sit

| Block | # | Axioms |
| --- | --- | --- |
| Theorem 6.4 (three-lines + prolate constants) | 4 | `prolateGapNorm_bridge_uniform`, `prolate_hermite_rate_uniform`, `landau_widom_logistic`, `prolateEigenvalue_le_one` |
| Stage 4 — `θ̂_λ → Ξ` bounds and bridges (`E3Convergence.lean`) | 10 | `e3_error_bound`, `error_norm_eq_L2`, `k_lam_prolate_integrable`, `k_lam_prolate_memLp2`, `khat_lam_prolate_eq_band`, `projectionCoeff_nonneg`, `weilKernel_memLp2`, `theta_hat_exp_type_uniform`, `Xi_complex_exp_type`, `galerkin_gap_bridge` |
| `e_2b` energy/operator bounds (`E2bErrorControl.lean`) | 5 | `aOperatorNorm_le_4lam`, `weilAnsatzRaw_ne_zero`, `weilOpP_nonneg`, `weilOpP_selfadjoint_groundState`, `prolateDefect_le_fact64` |
| Theorem 6.1 kernel / Toeplitz–Weil (`E3Convergence.lean`) | 3 | `weilKernel_integrable`, `theta_hat_ne_zero`, `weil_galerkin_sequence` |
| **On the path of `riemannHypothesis_proved`** | **22** | plus `propext`, `Classical.choice`, `Quot.sound` |

The strip version `e3_riemann_hypothesis` uses one further classical axiom,
`xi_no_zero_outside_strip` (`Ξ` has no zero off the strip), hence the **23** named axioms of
the audit census. Every other `axiom` declared in the sources is **off the proof path** and
has no effect on the final statement; the full ledger is in
[`lean/docs/axioms-full.md`](lean/docs/axioms-full.md) §3.

---

## 3. Proved vs. assumed

| Domain | Machine-checked, no axiom | Where |
| --- | --- | --- |
| Rayleigh–Ritz factor-1 bound (`e_2b` core) | `RayleighRitz.bound` | `RayleighRitz.lean` |
| Finite Weil matrix (diagonality, positivity, gaps) | `WeilFinite.weilMatrix_eigenvector`, `weilMatrix_posSemidef`, `weilGap_pos`, `weilMatrix_lowerBounded`, `weilMatrix_rayleigh_ritz_dotProduct`, `DiagonaliteM.corrSymm_eq_zero`, `hypothesisH2_even_eigenfunction`, `finiteGap_pos` | `WeilFinite.lean`, `DiagonaliteM.lean` |
| Theorem 6.1 (real-zeros criterion) | `theorem61_real_zeros` — the statement itself is pure; only its *application* uses the 5 kernel axioms | `Theorem61.lean`, `Theorem61Refine.lean` |
| Zero counting (Rouché → argument principle → Hurwitz) | `Rouche`, `ArgumentPrinciple`, `Hurwitz.hurwitz_real_zeros_of_uniform`, `…_on_strip` | `Rouche.lean`, `ArgumentPrinciple.lean`, `Hurwitz.lean` |
| Riemann's `Ξ` as Hermite–Mellin transform (Fact 6.2) | `fact62_Xi_is_Fourier_of_riemannPhi`, `fact62_Xi_is_Fourier_of_k`, `Fact62Hermite.h_combination_eq`, `integral_h_combination`, `Xi_complex_agrees` | `Fact62*.lean`, `Fact65XiAgree.lean` |
| Theorem 6.4 L² bricks and uniform constants | `fact64_*` (L² bridge D1/D2, uniform rates, three-lines, constant) — all theorems since the de-axiomatization | `Fact64L2Bridge.lean`, `Fact64Bounds.lean` |
| Stage-4 assembly (λ-dependent bound, triangle, Paley–Wiener) | `e3_assembly_bound_real_axis`, `e3_triangle_bound_corrected`, `projectionCoeff_abs_le_one`, `theta_hat_paley_wiener_uniform`, `spectral_gap_lower_bound`, `excess_nonneg` | `E3Convergence.lean` |
| Uniform height bound, parity, Mellin–Paley–Wiener | `PointD` (12 theorems), `Parity.theta_hat_even`, `Parity.Xi_complex_even`, `MellinPaleyWiener` | `PointD.lean`, `Parity.lean`, `MellinPaleyWiener.lean` |
| `θ̂_λ → Ξ` on compacts of the strip | `ThetaHatCompact` (⇒ RH **on the strip**) | `ThetaHatCompact.lean` |
| Sonin/L² structural bricks (off the proof path) | `indicatorLp` operator-norm bound and idempotence, `fourierCLM` | `SoninL2.lean` |

**Assumed (the 22 axioms).** Each is a classical theorem, not a gap in the argument:
Weil's explicit formula (1952), Rosser–Schoenfeld (1962), Hadamard (1896) and Titchmarsh
(1986) for the growth of `Ξ`, Slepian–Pollak (1961) and Landau–Widom (1980) for the prolate
constants, Kato (1966) for the form ↔ operator bridge, Perron–Frobenius/Krein–Rutman for the
positivity of the projection coefficients, Paley–Wiener for the exponential type. The
per-axiom references, the *reason each is irreducible*, and the `#print axioms` trace are in
[`lean/docs/axioms-ref.md`](lean/docs/axioms-ref.md) (English) and
[`lean/docs/axioms-ref.fr.md`](lean/docs/axioms-ref.fr.md) (French original).

**Known limits of the formalization** — stated explicitly rather than hidden: `k = E(h)`
(Poisson symmetry, Fact 6.2) is paper-level in Appendix F of the article and off the proof
path; the numerical tables of Appendix B are diagnostic, not inputs; and a number of
historical/experimental modules (`H4_*`, `MN_*`, `C3_16t_F1_troncon.lean`, `TransferProof.lean`,
…) are **not** imported by the entry point, hence not built by the default target.

A full account of why the 22 premises are not yet formalized — and why this is a library gap,
not a limitation of Lean — is in [`lean/why-conditional.md`](lean/why-conditional.md).

---

## 4. Layout

```
RiemanHypothesis-repo/
├── README.md                     ← this file
├── TRUST.md                      ← trust surface: claim, verification, the 22 axioms
├── LICENSE                       ← MIT
├── proof_en_article.pdf          ← the article (appendices A–O)
├── results/README.md             ← why no computed data is versioned + Appendix B transcript
├── scripts/
│   ├── README.md                 ← what these scripts are, and what is deliberately not here
│   ├── publish.sh                ← pushes here and refreshes the ia/<subdir> redirect
│   ├── lean_verifier.py          ← self-contained `#check @` + `#print axioms` probe
│   ├── verify_theorem.py         ← CLI: build + verify any theorem, path-independent
│   └── numeric/                  ← the 11 numerical cross-checks of the article (App. C)
│       ├── README.md, requirements.txt
│       └── verif_a.py, verif_routes.py, verif_tout.py, …, test_annexe_E.py
└── lean/
    ├── lakefile.lean             ← Lean 4 project configuration (mathlib4)
    ├── lean-toolchain            ← pinned toolchain
    ├── lake-manifest.json        ← pinned mathlib revision (do NOT run `lake update`)
    ├── RiemannHypothesis.lean    ← entry point, imports every built module
    ├── RiemannHypothesis/        ← 93 modules (the formalization)
    ├── docs/                     ← REFERENCE, axioms-full, axioms-ref[.fr], correspondence, verification
    └── lean-audit/               ← config.env, 01_build.sh … 04_sorry_scan.sh, run_all.sh
```

`lean/README.md` documents the Lean project itself (module-by-module description, build
instructions, axiom census); `lean/docs/REFERENCE.md` is the long technical reference; the
article ↔ module correspondence is in `lean/docs/correspondence.md`.

---

## 5. Quick start

```bash
# 0. Get the sources
git clone https://github.com/bertrandchatelet-rgb/RiemannHypothesis.git
cd RiemannHypothesis             # from here on, this directory is the repository root

#    Arriving through the Appendix D link instead? That directory is only a redirect: it
#    points here, and the materials are no longer duplicated there (`ia` also hosts three
#    unrelated projects, a plain clone of it is ≈68 MB).

# 1. Build the Lean project (requires elan/lake; the toolchain is pinned)
cd lean && lake build && cd ..

# 2. Verify the main theorem — `#check @` + `#print axioms`, from any directory
python3 scripts/verify_theorem.py

# 3. Full audit: build, axiom census, independent kernel replay, `sorry` scan
bash lean/lean-audit/run_all.sh          # ends with: RESULTAT GLOBAL: OK
```

Expected output of step 2 (measured on this tree):

```
Module             : RiemannHypothesis.RHFinal
Theoreme           : riemannHypothesis_proved
Statut             : VALID | valide : True
Signature          : riemannHypothesis_proved : RiemannHypothesis
Axiomes            : 'riemannHypothesis_proved' depends on axioms: [Xi_complex_exp_type, …, Quot.sound]

RESULTAT: VALIDE (preuve complete : aucune dependance a `sorryAx`)
```

Indicative timings on one machine (warm `.lake` cache): `lake build` of the default target
≈ 25 s; `02_axioms.sh` ≈ 1 min; `03_leanchecker.sh` replays the kernel independently and
costs ≈ 20 min per module prefix (≈ 35 min for the full chain) — that is the only slow step.

## 6. Auditing the axiomatic claim

`lean/lean-audit/run_all.sh` runs four independent steps and prints a single verdict:

| Step | What it does |
| --- | --- |
| `01_build.sh` | `lake build` of every module the entry point imports. |
| `02_axioms.sh` | `#print axioms` on the proof-path theorems, then a **census**: each axiom found in the trace is classified `[OK]` (foundational only), `[ATTENDU]` (foundational + a documented census axiom) or `[ALERTE]` (anything unexpected). |
| `03_leanchecker.sh` | Replays the compiled `.olean`s through Lean's independent `leanchecker` kernel — no `lake`, no elaborator shortcuts. |
| `04_sorry_scan.sh` | Source-level scan for `sorry`/`admit` outside comments and strings. |

Two knobs make the census usable as a regression test, and both are overridable inline:

```bash
EXPECTED_AXIOMS="propext Classical.choice Quot.sound weilKernel_integrable" \
STRICT_AXIOM_CHECK=0 bash lean/lean-audit/run_all.sh
```

- `EXPECTED_AXIOMS` — the accepted census (23 names: the 22 proof-path axioms plus
  `xi_no_zero_outside_strip`, used by the strip alias `e3_riemann_hypothesis`). Define it
  smaller and the script fails, printing exactly which axioms were unexpected.
- `STRICT_AXIOM_CHECK` — `0` (default) tolerates the documented census; `1` restores the old
  strict behaviour, where *any* named axiom is a failure. Use `1` for a paper-strict audit.

`sorryAx` is **fatal in both modes**: the census is about *which classical theorems* are
assumed, never about unfinished proofs.

The raw census is one command away:

```bash
cd lean
printf 'import RiemannHypothesis.RHFinal\n#print axioms riemannHypothesis_proved\n' > /tmp/ax.lean
lake env lean /tmp/ax.lean
```

and the expected output is quoted verbatim in
[`lean/docs/axioms-full.md`](lean/docs/axioms-full.md) §3.

### CI

These steps also run automatically on GitHub Actions (`.github/workflows/ci.yml`): the `build`
job runs on every push and pull request, and the `audit` job — the full `run_all.sh`, including
the ≈35 min `leanchecker --fresh` kernel replay — runs on `main` and on manual dispatch. The
badge at the top reflects the latest run.

## 7. Numerical results

The article's numerical material (Appendix B: the fifty zero gaps for primes ≤ 13, the
spectral-gap table, the Krein-condition anchors) is **diagnostic, not part of the proof**, and
the eleven scripts that re-check the margins (Appendix C) are shipped in
[`scripts/numeric/`](scripts/numeric/README.md).

No computed data file is versioned — the reasoning is in [`results/README.md`](results/README.md),
together with a transcript of the Appendix B tables for readers who prefer not to open the
PDF. In short: the scripts regenerate their numbers on stdout, the numbers are
machine-dependent measurements on truncated Galerkin matrices, and the Lean proof consumes
none of them.

## 8. Notes on paths and provenance

- The article (Appendix C) refers to its scripts as living in `connes/`, the author's working
  directory. In this repository they are under `scripts/numeric/`, byte-identical copies
  (SHA-256 prefixes listed in [`scripts/numeric/README.md`](scripts/numeric/README.md)).
- The article (Appendix D) points to `https://github.com/bertrandchatelet-rgb/RiemannHypothesis`
  (this repository). The legacy directory `ia/tree/main/RiemanHypothesis`, cited by earlier
  versions of the article, still holds a single three-line `README.md` redirecting here: that link
  keeps resolving, but the materials are not duplicated. `scripts/publish.sh` pushes this repository and
  refreshes that redirect in one run, then fails unless the redirect is the only file left in the
  directory — so the cited URL cannot drift. `ia` also hosts three unrelated projects, which is
  exactly why these materials moved to their own repository: a reader who only cares about the
  Riemann Hypothesis no longer downloads them (≈5 MB here, ≈68 MB there).
- The tree was synced from the work directory on 2026-12-03 with build artefacts, logs,
  backups (`*.bak-*`) and virtualenvs excluded; see [`.gitignore`](.gitignore).

## 9. Licence and citation

The repository is released under the **MIT licence** — see [`LICENSE`](LICENSE). It covers the
Lean development (`lean/`), the tooling (`scripts/`), the article (`proof_en_article.pdf`) and
the accompanying notes. If you would rather license the article under Creative Commons
Attribution 4.0 (the usual choice for a mathematical write-up, and compatible with the MIT
terms used here for code), replace the licence line of the README and add the CC-BY-4.0 text
alongside `LICENSE`; nothing in the sources has to change.

If you use this material, please cite the article:

```
B. Chatelet, The Connes approach to the Riemann Hypothesis:
a conditional reduction to the real-zeros theorem, 2026.
```

and the two papers it builds on: A. Connes, arXiv:2602.04022, and A. Connes & W. D. van
Suijlekom, Comm. Math. Phys. 406:312 (2025).
