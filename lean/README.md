# Riemann Hypothesis — Lean 4 formalization (Connes 2026 approach)

Lean 4 formalization of the proof strategy in

> A. Connes, *The Riemann Hypothesis: Past, Present and a Letter Through Time*,
> arXiv:2602.04022 (Feb 2026)

**Status: build green, `0` `sorry`.** The end-to-end assembly
`riemannHypothesis_proved` (in `RiemannHypothesis/RHFinal.lean`) is *conditional* on the
**26 named axioms** listed in [`docs/axioms-ref.md`](docs/axioms-ref.md) — each a classical
theorem not yet available in mathlib — plus mathlib's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). No `sorryAx` occurs anywhere in the project.

## Layout

```
lean/
├── lakefile.lean              # Lean 4 project configuration (mathlib4)
├── lean-toolchain             # pinned toolchain
├── lake-manifest.json         # pinned mathlib revision
├── RiemannHypothesis.lean     # entry point — imports every built module
├── RiemannHypothesis/         # 93 modules (the formalization)
├── docs/
│   ├── REFERENCE.md           # full technical reference (status, axiom census, mapping)
│   └── axioms-ref.md          # the 26 axioms + `#print axioms` trace
└── lean-audit/                # independent audit tooling + Zulip help-wanted draft
```

🐍 The Python verification tooling now lives at the repository root, in
[`../scripts/`](../scripts/): [`verify_theorem.py`](../scripts/verify_theorem.py) (command
line) and [`lean_verifier.py`](../scripts/lean_verifier.py) (self-contained library).

## Build

```bash
cd lean
lake build            # builds the default target (all imported modules)
```

- Requires the Lean 4 version pinned in `lean-toolchain` and the mathlib4 revision pinned in
  `lake-manifest.json`.
- ⚠️ Do **not** run `lake update`: it ignores the pinned manifest, re-resolves mathlib to
  HEAD and switches the toolchain.

A single module can be checked with, e.g.:

```bash
lake build RiemannHypothesis.WeilFinite
```

## Check the axiomatic status

```bash
cat > /tmp/ax.lean <<'EOF'
import RiemannHypothesis
#print axioms riemannHypothesis_proved
EOF
lake env lean /tmp/ax.lean
```

`#print axioms` prints the transitive closure of the axioms a theorem depends on. The
expected output (26 named axioms + `propext`, `Classical.choice`, `Quot.sound`) and a
per-axiom bibliographic reference are in [`docs/axioms-ref.md`](docs/axioms-ref.md).

[`../scripts/verify_theorem.py`](../scripts/verify_theorem.py) (with the self-contained
[`../scripts/lean_verifier.py`](../scripts/lean_verifier.py)) automates the same check for any
theorem: it elaborates a probe module with `#check @…` + `#print axioms` and
reports `VALID` iff the probe compiles and does not depend on `sorryAx`.

## Documentation

| File | Content |
| --- | --- |
| [`docs/REFERENCE.md`](docs/REFERENCE.md) | Technical reference: project structure, per-file status tables, and short stubs linking to the three detailed files below. |
| [`docs/axioms-full.md`](docs/axioms-full.md) | Full axiom census (§3): transitive `#print axioms` closure, per-axiom references, `opaque`-object ledger, `WeilData` contract. |
| [`docs/correspondence.md`](docs/correspondence.md) | File ↔ article correspondence table (§5). |
| [`docs/verification.md`](docs/verification.md) | Verification tooling and the verified axiomatic state (§6). |
| [`docs/axioms-ref.md`](docs/axioms-ref.md) | The 26 proof-path axioms: `#print axioms` trace, canonical references, and why each is irreducible. |
| [`docs/axioms-ref.fr.md`](docs/axioms-ref.fr.md) | French original of the above (historical reference, kept as written). |
| [`lean-audit/`](lean-audit/) | Independent audit tooling (`lake build`, `#print axioms`, `sorry` scan) and a Zulip help-wanted draft. |

> ℹ️ A number of historical/experimental modules (`H4_*`, `MN_*`, `AppendixG_*`,
> `*Reduction.lean`, `_tmp_*`, …) are **not** imported by the entry point and are therefore
> not built by the default target. They are kept for reference and listed in
> [`docs/REFERENCE.md`](docs/REFERENCE.md) §1.
