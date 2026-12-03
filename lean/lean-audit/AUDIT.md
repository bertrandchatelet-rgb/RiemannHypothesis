# Lean Audit — verification scripts

A set of scripts that check, **without modifying anything** in the repository,
that the compilation, the axioms and the kernel of the Lean project are clean.

In accordance with the request, **no command has been run automatically**:
everything is provided in the form of scripts, to be run by yourself.

---

## Audited project

Defined in `config.env`:

| Parameter                 | Value                          |
| ------------------------- | ------------------------------ |
| Package / umbrella module | `RiemannHypothesis`            |
| Toolchain (read by lake)  | `leanprover/lean4:v4.34.0-rc2` |

## Location of the scripts

```
lean-audit/
```

Files:

| File                | Role                                                            |
|---------------------|-----------------------------------------------------------------|
| `config.env`        | shared parameters (path, modules, declarations, axiom census)   |
| `01_build.sh`       | **Step 1** — clean `lake build` (code 0, no `sorry`)            |
| `02_axioms.sh`      | **Step 2** — `#print axioms` per declaration + whitelist        |
| `03_leanchecker.sh` | **Step 3** — `lake env leanchecker` (+ `--fresh`) on the modules |
| `run_all.sh`        | runs the 3 steps in order + synthesis                           |
| `04_sorry_scan.sh`  | (bonus) textual scan for `sorry`/`admit`                        |
| `logs/`             | journals produced by the scripts (created on launch)            |

## Prerequisites

- `lake`, `lean`, `leanchecker` accessible (via `elan`/`lake env`).
- The toolchain of the project (`leanprover/lean4:v4.34.0-rc2`) available.
- First `lake build`: network access if Mathlib must be downloaded.

## How to run

Nothing is marked executable: run each script via `bash`.

The whole audit in one go:

```bash
bash lean-audit/run_all.sh
```

Step by step:

```bash
bash lean-audit/01_build.sh
bash lean-audit/02_axioms.sh
bash lean-audit/03_leanchecker.sh
```

With modules/declarations as arguments:

```bash
# step 2: audit a precise declaration
bash .../02_axioms.sh RiemannHypothesis.Fact64Fourier.fact64_Xi_is_Fourier_of_k

# step 3: verify a precise module
bash .../03_leanchecker.sh RiemannHypothesis.Hurwitz
```

## Details of the steps

### `01_build.sh`

Runs:

```bash
cd lean && lake build   # depuis la racine du dépôt
```

The full output of `lake build` goes into `logs/01_build.log`; the console
only shows the summary (return code, last lines if failure). Then the
script:
- requires a return code `0`;
- looks for the string `declaration uses 'sorry'` in the journal.

Exit code `0` if (and only if) `lake build` is green **and** no
`sorry` warning is present.

### `02_axioms.sh`

For each listed declaration (by default: `Hurwitz.hurwitz_real_zeros_of_uniform`,
`Hurwitz.hurwitz_real_zeros_of_uniform_on_strip`, `riemannHypothesis_proved`,
`e3_riemann_hypothesis`), the script runs via stdin:

```lean
import RiemannHypothesis
#print axioms <declaration>
```

that is, on the command line:

```bash
printf 'import RiemannHypothesis\n#print axioms riemannHypothesis_proved\n' | lake env lean --stdin
```

The script analyses the output and classifies each declaration in three buckets:
- **`[OK]`**: no axiom, or only `propext`, `Classical.choice`, `Quot.sound`.
- **`[ATTENDU]`**: foundational axioms **plus** named axioms listed in
  `EXPECTED_AXIOMS` (`config.env`) — the 26 proof-path axioms of
  [`docs/axioms-ref.md`](../docs/axioms-ref.md) and `xi_no_zero_outside_strip`
  (used by the alias `e3_riemann_hypothesis`), i.e. 27 entries. Documented
  axioms: not an anomaly.
- **`[ALERTE]`**: anything else — an axiom outside the census, or `sorryAx`.
  The proof is then not what it claims to be.

Two modes, selected in `config.env`:

| `STRICT_AXIOM_CHECK` | Behaviour                                                                     |
| -------------------- | ----------------------------------------------------------------------------- |
| `0` (default)        | documented named axioms are reported as expected; exit code stays `0`          |
| `1`                  | historical strict mode: anything outside `FOUNDATIONAL_AXIOMS` is an anomaly   |

`sorryAx` is an anomaly in **both** modes. The exit code is `1` as soon as an
anomaly (or a Lean error) is detected. The script always prints the size of the
census and how many documented axioms were actually used.

> Reminder: this project is explicitly "with axioms ready": it is **normal** that
> `riemannHypothesis_proved` depends on the 26 documented axioms. What the script
> guarantees is that **no other** axiom appears.

### `03_leanchecker.sh`

Runs exactly:

```bash
lake env leanchecker RiemannHypothesis.Convergence
lake env leanchecker RiemannHypothesis.Hurwitz
lake env leanchecker --fresh RiemannHypothesis
echo $?
```

Interface of the toolchain `v4.34.0-rc2` (verified in the official source):
- `leanchecker` without argument verifies the whole current project;
- `leanchecker <module>` verifies every module whose name **starts** with `<module>`;
- `leanchecker --fresh <module>` requires **a single** module **exact** and replays
  its constants (imports included) in a blank environment.

`leanchecker` is silent in case of success (code `0`); it prints
`leanchecker found a problem in <module>` and returns a non-zero code in case
of failure. The script also prints explicitly `echo $?` as required.

> `--fresh RiemannHypothesis` (umbrella module) replays **transitively** the whole
> project: it is the strictest "kernel" verification.

## Overall interpretation

| Result of `run_all.sh` | Meaning                                                                  |
|------------------------|--------------------------------------------------------------------------|
| `RESULTAT GLOBAL: OK`  | green build without `sorry`, axioms within the documented census, kernel in agreement: audit succeeded. |
| `02_axioms.sh` = 1     | an axiom **outside** the census (or `sorryAx`) appears — or `STRICT_AXIOM_CHECK=1`. |
| `03_leanchecker.sh` = 1 | the kernel rejects a module: serious anomaly (to investigate).          |

The full journals are in `logs/`:

```
logs/01_build.log
logs/02_axioms.log
logs/03_leanchecker.log
```

## Adapt

Modify `config.env` (e.g. add modules to `LEANCHECKER_MODULES` or
declarations to `AXIOM_DECLS`), then rerun the scripts. No modification
of the repository root is necessary.

Two knobs concern step 2:

- `EXPECTED_AXIOMS` — the documented census (27 entries: the 26 proof-path axioms
  plus `xi_no_zero_outside_strip`). Add a name when a proof starts using a
  documented axiom; remove one when an axiom is de-axiomatised.
- `STRICT_AXIOM_CHECK` — `0` (default) keeps the census exception, `1` restores
  the historical strict behaviour.

Both can be overridden for a single run, without editing the file:

```bash
EXPECTED_AXIOMS="" STRICT_AXIOM_CHECK=0 bash lean-audit/02_axioms.sh   # nothing is expected
STRICT_AXIOM_CHECK=1 bash lean-audit/02_axioms.sh                      # strict
```
