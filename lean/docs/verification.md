# Verification

> Extracted verbatim from [`REFERENCE.md`](REFERENCE.md) §6.

---

## 6. Verification (scripts/verify_theorem.py)

[`../../scripts/verify_theorem.py`](../../scripts/verify_theorem.py) (with the self-contained
[`../../scripts/lean_verifier.py`](../../scripts/lean_verifier.py)) builds a module and probes
`#check @` (signature) + `#print axioms` (axiom dependencies) of a theorem. A theorem is
**VALID** iff the probe compiles without error **and** does not depend on `sorryAx`.

```bash
cd ../..                                # repository root
python3 scripts/verify_theorem.py \
    --module RiemannHypothesis.RayleighRitz --theorem RayleighRitz.bound
```

Run on the structural core of `e_2b` (`RayleighRitz.bound`, the Rayleigh–Ritz factor-1 bound):

```
Status : VALID | Valid : True
Axioms : 'RayleighRitz.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Signature (`#check @RayleighRitz.bound`):

```
@RayleighRitz.bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  (T : H →ₗ[ℝ] H), (∀ (x y : H), inner ℝ (T x) y = inner ℝ x (T y)) →
    ∀ (φ₀ u : H) (ε₀ ε₁ : ℝ), T φ₀ = ε₀ • φ₀ → ‖φ₀‖ = 1 → ‖u‖ = 1 → ε₀ < ε₁ →
      (∀ (v : H), inner ℝ v φ₀ = 0 → ε₁ * ‖v‖ ^ 2 ≤ inner ℝ v (T v)) →
        1 - inner ℝ u φ₀ ^ 2 ≤ (inner ℝ u (T u) - ε₀) / (ε₁ - ε₀)
```

⇒ the theorem is **VALID** : it depends only on mathlib's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), **no `sorry`** (no `sorryAx`).

### 6.1 Axiomatic state of the proven core (verified by `#print axioms`)

All structural theorems are **free of `sorryAx` and of ad-hoc axioms** — they depend only
on mathlib's 3 standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Theorem                                                                            | Axioms                                    |
| ---------------------------------------------------------------------------------- | ----------------------------------------- |
| `RayleighRitz.bound` (factor-1 bound)                                              | `[propext, Classical.choice, Quot.sound]` |
| `toeplitzKernel_Dtilde_symmetric`<br>(H1.selfadjoint automatic)                    | idem                                      |
| `WeilFinite.weilMatrix_eigenvector`<br>(eigenvalues = diagonal entries)            | idem                                      |
| `WeilFinite.weilGap_pos` (positive gap<br>for all `j < k`)                         | idem                                      |
| `WeilFinite.weilMatrix_posSemidef`<br>(finite positivity)                          | idem                                      |
| `WeilFinite.weilMatrix_lowerBounded`<br>(finite lower bound, positive<br>constant) | idem                                      |
| `WeilFinite.weilMatrix_rayleigh_ritz_dotProduct`<br>(finite assembly)              | idem                                      |
| `DiagonaliteM.corrSymm_eq_zero` (Lemma<br>A : M diagonal)                          | idem                                      |
| `hypothesisH2_even_eigenfunction` (H2<br>: even eigenfunction derivable)           | idem                                      |
| `finiteGap_pos` (finite gap positive)                                              | idem                                      |
| `spectralGap_pos` (spectral gap<br>positive, via the bridge)                       | idem **+ `galerkin_gap_bridge`**          |
| `e2b_assembly_bound` (`e_2b` bound,<br>corrected)                                  | idem **+ `spectral_gap_uniform`**         |
