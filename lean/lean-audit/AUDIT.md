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
| `config.env`        | shared parameters (path, modules, declarations, whitelist)      |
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
cd /home/maths/rieman/lean && lake build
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

The script analyses the output and classifies each declaration:
- **`[OK]`**: no axiom, or only `propext`, `Classical.choice`, `Quot.sound`.
- **`[ALERT]`**: any other entry (`sorryAx`, user axiom, ...) — the
  proof is not unconditional.

The exit code is `1` as soon as an anomaly (or a Lean error) is
detected.

> Reminder: this project being explicitly "with axioms ready", it is **normal**
> that `riemannHypothesis_proved` depends on numerous documented axioms. The
> script lists them, it does not judge them.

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
| `RESULTAT GLOBAL: OK`  | green build without `sorry`, conform axioms, kernel in agreement: audit succeeded. |
| `02_axioms.sh` = 1     | non-foundational axioms (or `sorryAx`) appear: to be documented.         |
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
of the repository `/home/maths/rieman` is necessary.