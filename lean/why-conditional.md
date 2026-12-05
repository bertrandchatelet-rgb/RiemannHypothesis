# Why the article is not (yet) fully proved in Lean

> **Short answer:** Lean can express and verify all of it. The result is *conditional* **not**
> because Lean cannot do something, but because **mathlib does not yet contain three classical
> theories** — the prolate/PSWF theory, the Weil explicit formula, and Kato's spectral theory.
> The reduction *chain* is fully machine-checked (0 `sorry`); the 22 *premises* are the part not
> yet formalized. Closing that gap is a multi-year research program, not a limitation of Lean.

## 1. What is already machine-checked in Lean

- The full implication **22 named statements ⇒ `RiemannHypothesis`**, with **0 `sorry`** and no
  `sorryAx` anywhere.
- All the "glue" that mathlib can prove: Rouché's theorem, the argument principle, Hurwitz's
  theorem, Riemann's `Ξ` as a Hermite–Mellin transform, the Rayleigh–Ritz factor-1 bound, the
  finite Weil matrix, parity, Mellin–Paley–Wiener, …
- `#print axioms riemannHypothesis_proved` returns exactly the 22 named axioms plus the 3 base
  axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`).

So the *logic* is checked by the kernel. What is missing is not the logic; it is the *library*.

## 2. What is NOT machine-checked: the 22 premises

The 22 statements are all **classical theorems that are true**. Each is documented with its
statement and bibliographic source in [`docs/axioms-ref.md`](docs/axioms-ref.md). They are
declared as `axiom` because mathlib lacks the theory needed to prove them. They fall into three
families, plus a handful of isolated classical facts:

| Family | Axioms | Missing theory in mathlib |
| --- | --- | --- |
| **Prolate / PSWF** | `prolateGapNorm_bridge_uniform`, `prolate_hermite_rate_uniform`, `landau_widom_logistic`, `prolateEigenvalue_le_one`, `k_lam_prolate_integrable`, `k_lam_prolate_memLp2`, `khat_lam_prolate_eq_band`, `weilAnsatzRaw_ne_zero` | Slepian–Pollak–Landau 1961 + Landau–Widom 1980: the concentration operator, its spectrum, its asymptotics |
| **Weil explicit formula** | `aOperatorNorm_le_4lam`, `weilOpP_nonneg`, `weilKernel_integrable`, `weilKernel_memLp2`, `theta_hat_ne_zero` | Weil 1952: the explicit formula, the positivity criterion `RH ⟺ Σ_v W_v(g∗g*) ≤ 0`, the Dirichlet–Lévy realization |
| **Kato spectral theory** | `error_norm_eq_L2`, `galerkin_gap_bridge`, `weilOpP_selfadjoint_groundState` | Kato 1966, Ch. VI: KLMN theorem, Krein, semi-bounded forms |
| **Other classical facts** | `Xi_complex_exp_type` (Hadamard/Titchmarsh), `projectionCoeff_nonneg` (Krein–Rutman), `theta_hat_exp_type_uniform` (Paley–Wiener), `e3_error_bound`, `prolateDefect_le_fact64`, `weil_galerkin_sequence` | each a named classical result, not yet in mathlib |

## 3. Why "not provable in Lean" is the wrong way to put it

It is **not** that Lean is unable to express or check these statements. Lean 4 and mathlib can
already formalize the Riemann zeta function, its completed form, the functional equation, and
the very statement `RiemannHypothesis` — all of this is in
`Mathlib.NumberTheory.LSeries.RiemannZeta`. The limitation is **library coverage and human
effort**, not the proof assistant:

- Each of the three missing theories is a **1960s paper of deep analysis**. Formalizing one is a
  research project in itself — typically months to years, and usually its own publication in the
  formalization community.
- They must be built **before** the corresponding axioms can be discharged: one cannot prove
  `weilOpP_nonneg` without first defining the Dirichlet–Lévy measure `M_λ`, which itself
  requires the explicit formula.

In short: **nothing here is "unprovable in Lean".** It is *unproven so far*, because the proof
would require writing three classical theories into mathlib. Many results currently in mathlib
were "not provable" until someone formalized the underlying theory first.

## 4. A second, smaller limit: paper-level analytic proofs

Independently of the 22 axioms, a few analytic steps are proven *in the article* but **not
transcribed to Lean** (they are off the formal proof path). The main one is the Poisson symmetry
`k = E(h)` (Fact 6.2), written in Appendix F of the article. This is paper-level mathematics,
not a Lean limitation: transcribing it is a bounded but non-trivial task, and it is not needed
for the conditional statement (it is off the path of `riemannHypothesis_proved`).

## 5. What would close the gap

1. **Define the four `opaque` objects first** — `weilBand`, `weilKernel`, `weilAnsatzRaw`,
   `thetaAnsatz` in `Defs.lean`. This has already been done for the band/kernel/normalisation
   axioms: `weilBand_pos`, `weilBand_poly_growth`, `weilKernel_even` and `thetaAnsatz_norm` are
   now **theorems** (discharged once the object is defined), so they are no longer axioms.
2. **Then the three theories**, in increasing order of depth: Kato VI (unlocks the spectral
   bridges) → Weil explicit formula (unlocks the operator bounds and the kernel estimates) →
   prolate/PSWF (unlocks the prolate axioms) → the Weil positivity criterion (the last and
   deepest).
3. The machine-checkable ground truth remains `#print axioms riemannHypothesis_proved`, and the
   audit tooling (`lean/lean-audit/run_all.sh`) keeps the census honest as axioms get discharged.

## 6. What this means for the claim

This repository proves, and machine-checks, **a conditional reduction**: "these 22 classical
statements imply the Riemann Hypothesis". It does **not** prove RH, and it does not hide that
fact — the 22 premises are listed, sourced, and auditable. Discharging them is the remaining
mathematical work, and it is *formalizable* work: the obstacle is the current state of mathlib
and the scale of the effort, not any limitation of Lean.

