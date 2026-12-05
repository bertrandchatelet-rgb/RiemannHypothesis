# File ↔ article correspondence

> Extracted verbatim from [`REFERENCE.md`](REFERENCE.md) §5.

---

## 5. Correspondence with the article

| Lean file                                                                                                 | Section of the article / content |
| --------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Basic.lean`                                                                                              | §6.2, §6.4 — even functions, E,<br>Hermite |
| `Theorem61.lean`,<br>`ToeplitzRealZeros.lean`                                                             | §2 — Thm 6.1 real-zeros criterion |
| `WeilQuadraticForm.lean`                                                                                  | §2, §4.1 — QW_λ, A_λ, rank-two<br>decomposition |
| `DirichletLevy.lean`                                                                                      | §4.1, §11.2 — Lévy measure `M_λ`,<br>symbol `D_λ(ξ)`, and the identity<br>`D_λ(ξ) + C(λ) = ∫(1−cos ξt)dM_λ`<br>(`dirichletLevy_identity`, PROVED) |
| `DirichletLevyOperator.lean`                                                                              | §2 (Théorème A), §11.2 — operator<br>`A_λ^geo`: self-adjointness,<br>positivity, inverse triangle<br>inequality `Q^geo(|G|) ≤ Q^geo(G)` |
| `DirichletLevySpectrum.lean`                                                                              | §2 (Théorème A) — deep spectral<br>content: compact resolvent via<br>`D_λ(ξ) → ∞`, discrete spectrum,<br>strict Perron–Frobenius sign-change<br>argument |
| `ProlateOperator.lean`,<br>`ProlateRate.lean`,<br>`SlepianPollakLandau.lean`,<br>`WeylCertification.lean` | §4, §8.5 — prolate, leakage 4√π, Weyl<br>certification |
| `ZetaFunction.lean`,<br>`Convergence.lean`,<br>`E3Convergence.lean`                                       | §5, §6.5, §6.6 — Ξ, Theorem 6.4, Hurwitz |
| `Fact62.lean`,<br>`Fact62Derivation.lean`,<br>`Fact62Fourier.lean`,<br>`Fact62Hermite.lean`               | §6.2, Annexe F —<br>**identité de Fourier PROUVÉE** : θ ↔<br>jacobiTheta ↔ completedRiemannZeta₀<br>(Mellin), Poisson FE, symétrisation ;<br>dérivation `riemannPhi = Φ`, parité,<br>changement de variable, et<br>`Ξ = 𝓕(fact62FourierK)` (0 axiome) ;<br>partie Hermite de F.5 (F.16, F.17,<br>unicité) prouvée dans<br>`Fact62Hermite.lean`. L'assemblage<br>`k = E(h)` (F.4) reste au niveau<br>papier |
| `Fact65XiAgree.lean`                                                                                      | §6.2 — **`Xi_complex_agrees` PROVED**<br>: identification of `Xi_complex` on<br>the real axis with `Xi_function`, via<br>B1 + B3 (`∫₁^∞ ippG t = 1/2`) — no<br>longer an axiom |
| `E1SimplicityParity.lean`                                                                                 | `e_1` — simplicity + parity |
| `E2aMeasurement.lean`                                                                                     | `e_2a` — excess measurement |
| `E2bErrorControl.lean`                                                                                    | `e_2b` — approximation proof<br>(skeleton) |
| `Fact64L2Bridge.lean`                                                                                     | §6.5 (Theorem 6.4), pont (ii) —<br>**`L²` bricks PROVED (0 axiom)** :<br>Plancherel-différence<br>`‖𝓕 f − 𝓕 g‖ = ‖f − g‖` (D1) +<br>spectral Gaussian mass-1 measure and<br>Schwartz tail (D2), feeding the<br>analytic axiom<br>`prolateDefect_le_fact64` |
| `DirichletLevyReduction.lean`                                                                             | §4.1 — **re-attribution module**<br>(compiled, 0 `sorry`) : reduces<br>`integral_one_minus_cos_levyContinuous`<br>to three classical external facts<br>(Laplace cosine + Gauss digamma series<br>+ dominated convergence), external to<br>the Letter |
| `XiComplexExpTypeReduction.lean`                                                                          | §6.5 — **re-attribution module**<br>(compiled, 0 `sorry`) : reduces<br>`Xi_complex_exp_type` to the classical<br>growth of `ξ` (Hadamard 1896 /<br>Titchmarsh §2.12), external to the Letter |
| `AOperatorNormReduction.lean`                                                                             | §6.4 — **re-attribution module**<br>(compiled, 0 `sorry`) : reduces<br>`aOperatorNorm_le_4lam` to the Weil<br>explicit formula (Weil 1952 +<br>Rosser–Schoenfeld 1962 + von Mangoldt<br>1895), external to the Letter |
| `Stage4Reduction.lean`                                                                                    | §6.5–6.6 — **re-attribution module**<br>(compiled, 0 `sorry`) : the ten Stage-4<br>re-attributions (eight genuine bridges;<br>two of them — `weilBand_pos` /<br>`weilBand_poly_growth` — are now<br>**theorems**) re-declared as classical<br>external facts (Weil 1952 / S-P-L 1961 /<br>Landau–Widom 1980 / Kato 1966 /<br>Perron–Frobenius–Krein–Rutman /<br>Paley–Wiener 1934), external to the Letter |
| `E3Convergence.lean`                                                                                      | `e_3` — convergence to Ξ ⇒ RH |
| `Rouche.lean`,<br>`ArgumentPrinciple.lean`,<br>`Hurwitz.lean`                                             | Hurwitz chain — argument principle ⇒<br>Rouché ⇒ Hurwitz (zeros preserved at<br>the limit) +<br>`hurwitz_real_zeros_of_uniform_on_strip`<br>(strip version) |
| `MellinPaleyWiener.lean`                                                                                  | Mellin–Paley–Wiener bridge + compact<br>strip separation (Stage 3) |
| `Parity.lean`                                                                                             | parity of Ξ and θ̂_λ (functional<br>equation + change of variables) |
| `ThetaHatCompact.lean`                                                                                    | `theta_hat_converges_Xi_proved`<br>(compact strip) +<br>`e3_riemann_hypothesis_on_strip` (RH<br>on the strip) |
| `RHFinal.lean`                                                                                            | final RH assembly —<br>`e3_riemann_hypothesis` +<br>`riemannHypothesis_proved` (replaces<br>the axiom `theta_hat_converges_Xi`) |
| `TraceFormula.lean`,<br>`LocalTraceFormula.lean`                                                          | trace-formula — explicit formula +<br>Connes trace formula (the local trace,<br>Sonin positivity and global assembly<br>axioms have been removed) |
| `FrobeniusF1.lean`,<br>`ArithmeticRiemannRoch.lean`                                                       | plans B2/B3 — Frobenius over 𝔽₁, Spec<br>ℤ, arithmetic Riemann–Roch |
| `Theorem61Refine.lean`                                                                                    | factorization of the former<br>`theorem61_galerkin_passage`<br>(truncation zeros derived from<br>interlacing — depends on<br>`c3_root_deriv_outside_of_root_inside`<br>+ `derivative_roots_in_disk`) |
| `ToeplitzInterlacing.lean`                                                                                | corrected Toeplitz interlacing<br>(minimal eigenvector of a PSD Toeplitz<br>matrix) |
| `RayleighRitz.lean`,<br>`WeilFinite.lean`, `DiagonaliteM.lean`                                            | the proven structural core of `e_2b`<br>(Lemma A, factor-1 bound, gap) |
| `SoninSpace.lean`,<br>`AdeleClassSpace.lean`                                                              | §7.1–7.6 — geometric perspective |
| `BlockingPoints.lean`                                                                                     | §9 — open gaps summary |

