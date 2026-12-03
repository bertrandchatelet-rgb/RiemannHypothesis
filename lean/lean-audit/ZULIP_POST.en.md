# Zulip post template — Lean formalization of Connes 2026 (help wanted)

> How to use this file
> - `[SQUARE BRACKETS]` = to be filled in by you.
> - Post the **Title** + **Body** in the `#mathlib4` stream as a new topic (after a short hello in `#new members`).
> - Keep the tone **honest and conditional**: never "RH is proved". The strength of the post is the `#print axioms` transparency.
> - Have the repository, the CI and the per-axiom issues ready **before** posting (see Appendix C).

---

## Title

Formalizing Connes' 2026 RH approach in Lean 4 — 26 classical results missing from Mathlib (help wanted)

---

## Body

Hello everyone,

I've been building a Lean 4 + Mathlib formalization of the proof strategy in A. Connes,
*The Riemann Hypothesis: Past, Present and a Letter Through Time* (arXiv:[2602.04022], 2026):
`[REPO URL]`.

**I want to be very clear about the status.** This is **not** a proof of RH in Lean.
It is a **conditional formalization**: the final statement
`riemannHypothesis_proved` compiles with **0 `sorry`** and **0 errors**, and its
`#print axioms` output shows that it depends only on **26 non-standard axioms**
(plus Lean's three logical constants `propext`, `Classical.choice`, `Quot.sound`).
Each of those 26 axioms is a **named bookmark to a classical theorem that Mathlib does
not yet contain** (Weil explicit formula, Dirichlet–Lévy kernel, prolate spheroidal wave
functions, Kato's spectral theory, Paley–Wiener, …).

So the theorem is *machine-checked given these 26 assumptions*, and my goal is to
**discharge them**, one by one, by upstreaming the corresponding pieces into Mathlib.

### The `#print axioms` trace (the "reserve")

```text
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

### What I'm asking for

I would love help from anyone interested in **closing these Mathlib gaps** — ideally as
**small, generic, reusable Mathlib lemmas**, so contributions don't depend on my project.
I have opened **one GitHub issue per axiom** (label `Mathlib gap` / `help wanted`), each with:

- the **minimal Lean statement** (written in terms of Mathlib, importable on its own),
- the **paper reference** (DOI),
- a **difficulty estimate** and where it would fit in Mathlib.

### Missing pieces, grouped by theme (roughly easiest → hardest)

| Block | # axioms | What is missing from Mathlib | Refs |
| --- | --- | --- | --- |
| Theorem 6.1 — Toeplitz–Weil kernel | 5 | Weil explicit formula; Dirichlet–Lévy kernel `η_λ` on the measure `M_λ`; convergence of spectral projectors (Weierstrass/Morera) | Weil 1952; [S–P–L 1961] |
| Theorem 6.4 — PSWF | 4 | Theory of prolate spheroidal wave functions / concentration operator; Landau–Widom logistic transition | [S–P–L 1961]; [Landau–Widom 1980] |
| Stage 4 — E3 bounds | 12 | Bounds from the explicit formula; Kato VI spectral theory (KLMN/Krein); Paley–Wiener / Hadamard / Titchmarsh growth; Perron–Frobenius | [Kato]; [Paley–Wiener 1934]; [Titchmarsh] |
| e_2b — energy/operator | 5 | Weil positivity criterion `RH ⟺ Σ_v W_v(g*g*) ≤ 0`; Dirichlet–Lévy realisation; Plancherel | Weil 1952; [Rosser–Schoenfeld 1962] |

I have already **de-axiomatized** several entries of this list
(see the repository's README §3 and the reference file), so progress is happening.

### Reproducibility (please check me!)

Everything is public and CI-checked: `[REPO URL]`. To reproduce locally:

```bash
git clone [REPO URL] && cd [REPO]
lake build                                       # expected: 0 errors, no "sorry"
lake env leanchecker --fresh RiemannHypothesis   # kernel re-check, expected: silent, exit 0
printf 'import RiemannHypothesis.RHFinal\n#print axioms riemannHypothesis_proved\n' > _probe.lean
lake env lean _probe.lean                        # should match the trace above
```

Toolchain: `leanprover/lean4:v4.34.0-rc2`; Mathlib pin in `lake-manifest.json`.

### Where to reply

Happy to discuss here in `#mathlib4`, or on the GitHub issues. If a specific gap looks
interesting to you, drop a comment on its issue and we can coordinate. Thanks a lot for
reading — any pointer to existing Mathlib work on these topics is very welcome.

`[YOUR NAME / HANDLE]`

---

## Appendix A — short version (if a long post is discouraged)

> Hello! I'm formalizing Connes' 2026 RH strategy in Lean 4 ([REPO URL]). It compiles with
> 0 `sorry` but is **conditional on 26 axioms** that are classical results missing from
> Mathlib (Weil explicit formula, Dirichlet–Lévy, PSWF, Kato, Paley–Wiener…). The
> `#print axioms` trace is in the repository. I'm looking for help **upstreaming** these
> gaps as small generic Mathlib lemmas; one issue per axiom with minimal statements + refs.
> Pointers to existing Mathlib work very welcome. Thanks!

## Appendix B — anticipated questions (keep ready)

- **"Is RH proved?"** No. It is a **conditional** theorem: 26 classical assumptions are
  declared as axioms. The `#print axioms` output is the exact list.
- **"Why axioms and not `sorry`?"** Axioms are **tracked** by the kernel and show up in
  `#print axioms`; `sorry` would be hidden dishonesty. Each axiom here is a **named
  bookmark** with a docstring pointing to the classical theorem and a DOI.
- **"Isn't 26 axioms a lot?"** Yes — that's exactly why I'm asking for help, and why I've
  split them into atomic issues and prioritize by tractability.
- **"Why not develop everything in a companion repo first?"** That's the plan for the
  larger theories (explicit formula, PSWF); small lemmas can go straight to Mathlib.

## Appendix C — pre-post checklist (do this BEFORE posting)

- [ ] Repo is public, with a clear **README "Status"** section (0 sorry, 26 axioms, trace).
- [ ] CI (GitHub Actions) runs `lake build` + `#print axioms` + `leanchecker --fresh`.
- [ ] `AXIOM_GAPS.md` present (one entry per axiom: statement, ref, difficulty).
- [ ] One GitHub **issue per axiom**, label `Mathlib gap` / `help wanted`.
- [ ] Toolchain and Mathlib revision pinned and committed.
- [ ] Short intro posted in `#new members`.
- [ ] Post published in `#mathlib4` as a new topic (and echoed in `#general` if useful).
- [ ] Never write "RH proved" anywhere — always "conditional formalization".
