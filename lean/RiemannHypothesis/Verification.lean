/-
# Verification.lean — final theorem + axiom dependency trace

Entry point recommended for a public repository (see
`process-preuve/lean-depot.md`, "Un fichier `MainTheorem.lean` (ou
`Verification.lean`) sans `sorry`"). It states the final theorem
`riemannHypothesis_proved` (mathlib's standard `RiemannHypothesis`) and prints
the raw `#print axioms` trace, i.e. the *complete* transitive list of

* the standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, and
* the documented mathematical `axiom`s of this project.

It contains **no `sorry`**. A green `lake build` therefore certifies the
*conditional* reduction

    (documented axioms) ⟹ RiemannHypothesis,

i.e. the architecture "aux axiomes près" : it does **not** prove RH
unconditionally.
-/

import RiemannHypothesis.RHFinal

/- The final theorem: mathlib's standard `RiemannHypothesis`. No `sorry`. -/
#check riemannHypothesis_proved

/- Strip-level intermediate: RH for the zeros of `Xi_complex` inside the
   strip `|im z| < 1/2`, before removing the trivial zeros of ζ. -/
#check e3_riemann_hypothesis

-- Complete transitive axiom set of the final theorem:
#print axioms riemannHypothesis_proved

-- Complete transitive axiom set of the strip-level intermediate:
#print axioms e3_riemann_hypothesis
