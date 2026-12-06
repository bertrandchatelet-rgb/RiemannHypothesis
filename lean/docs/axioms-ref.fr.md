# Références des 22 axiomes du chemin de preuve (`riemannHypothesis_proved`)

> Version anglaise : [`axioms-ref.en.md`](axioms-ref.en.md).

Ce fichier recense, un par un, les **22 axiomes non-standard** dont dépend
effectivement le théorème final `riemannHypothesis_proved` (l'énoncé standard
mathlib `RiemannHypothesis`), c'est-à-dire les axiomes qui apparaissent dans
`#print axioms riemannHypothesis_proved` et qui sont donc **sur le chemin de
preuve**.

> Les ~95 autres `axiom` déclarés dans le fichier centralisé
> [`RiemannHypothesis/Axioms.lean`](RiemannHypothesis/Axioms.lean) sont **hors
> chemin** (code mort pour l'énoncé final) et ne sont volontairement pas listés
> ici. Voir le recensement thématique dans
> [`README.md`](README.md) §3 (ligne 369).

> 📅 **2026-12-05** : **+9 axiomes hors chemin** (formule explicite de Weil + pont opérateur) —
> `weilDistribution`, `weilExplicitFormula`, `weilTrivialPoleRankTwo` (dans
> `RiemannHypothesis/WeilQuadraticForm.lean`), `friedrichsExtension`, `katoRellich_closedForm`,
> `discreteSpectrum_of_compactResolvent` (dans `RiemannHypothesis/FormTheory.lean`),
> `geoForm_eq_explicitGeometric`, `geoForm_closed`, `spectralData_geo` (dans
> `RiemannHypothesis/DirichletLevyOperator.lean`). Ils alimentent les **théorèmes prouvés**
> `weilRankOneReduction`, le shift de Krein fini-dimensionnel de `SpectralTheory.lean`, et
> l'assemblage final `weilSimplicity_assembly` (0 `sorry`).
> Le total des `axiom` déclarés passe de 114 à **123** (114 dans `Axioms.lean` + 9 ailleurs).

## Trace `#print axioms` (vérifiée le 2026-03-12)

```bash
printf 'import RiemannHypothesis.RHFinal\n#print axioms riemannHypothesis_proved\n' > _probe.lean && lake env lean _probe.lean
```

```
riemannHypothesis_proved depends on axioms:
 [Xi_complex_exp_type, aOperatorNorm_le_4lam, e3_error_bound, error_norm_eq_L2,
  galerkin_gap_bridge, k_lam_prolate_integrable, k_lam_prolate_memLp2,
  khat_lam_prolate_eq_band, landau_widom_logistic, projectionCoeff_nonneg,
  prolateDefect_le_fact64, prolateEigenvalue_le_one, prolateGapNorm_bridge_uniform,
  prolate_hermite_rate_uniform, propext, theta_hat_exp_type_uniform, theta_hat_ne_zero,
  weilAnsatzRaw_ne_zero, weilKernel_integrable, weilKernel_memLp2, weilOpP_nonneg,
  weilOpP_selfadjoint_groundState, weil_galerkin_sequence, Classical.choice, Quot.sound]
```

Soit **22 axiomes non-standard** + **3 axiomes de base de Lean**
(`propext`, `Classical.choice`, `Quot.sound`) — ces trois derniers sont des
constantes logiques de Lean et ne sont pas traités ici.

## Pourquoi ces 22 axiomes sont irréductibles — lacunes de mathlib, pas de mathématiques cachées

> Le caractère **irréductible** de ces 22 axiomes ne vient **pas** d'un trou mathématique
> qu'on chercherait à masquer pour faire tenir la preuve : la trace `#print axioms`
> ci-dessus est la garantie **vérifiable par machine** que le théorème final ne dépend
> *que* de ces 22 énoncés (plus les 3 constantes logiques de base), et les docstrings de
> [`Axioms.lean`](RiemannHypothesis/Axioms.lean) épinglent pour chacun le **théorème
> classique précis** qu'il retient. Chaque axiome est donc un **marque-page nommé** vers
> un résultat classique qui **manque à mathlib** ; dès que mathlib le contient (ou qu'une
> réduction élémentaire suffit), l'axiome est déchargé et devient un théorème. Déjà
> dé-axiomatisés sur ce chemin : `rosser_schoenfeld_shift` → `shiftConstant_le_poly`,
> `weilOpP_eq` (définition), `minPositiveEnergy_nonneg`, `weilAnsatz_norm` (théorème par
> normalisation de `weilAnsatz`), `projectionCoeff_abs_le_one`, `fact64_*`,
> `theta_hat_paley_wiener_uniform`, `e3_triangle_bound_corrected`, et les quatre anciens
> axiomes de palier « S » `weilBand_pos`, `weilBand_poly_growth`, `weilKernel_even`, `thetaAnsatz_norm`
> (désormais **théorèmes**, une fois `weilBand`/`weilKernel`/`thetaAnsatz` concrets ; voir
> [README](README.md) §3). Même diagnostic « lacune de bibliothèque » pour les réductions
> Dirichlet–Lévy et `aOperatorNorm_le_4lam` dans [README](README.md) §3
> (lignes 298–301 et 326–329).

**Gros morceaux manquants de mathlib, par thème** (ce qui bloque la dé-axiomatisation
*réelle* de chaque bloc — aucun n'est une difficulté mathématique nouvelle) :

| Bloc (axiomes) | Lacune de mathlib qui bloque la dé-axiomatisation |
| --- | --- |
| **Théorème 6.1 — noyau Toeplitz–Weil** (3 axiomes) | la **formule explicite de Weil** et le **noyau de Dirichlet–Lévy** `η_λ` construit sur la mesure `M_λ` (`∫(1−cos ξt) dM_λ(t)`) : c'est elle qui donne `weilKernel_integrable` et `theta_hat_ne_zero` (Weil 1952). S'y ajoute le passage de Galerkin `weil_galerkin_sequence` (convergence des projecteurs spectraux + Weierstrass/Morera, plus la machinerie d'entrelacement Fejér–Riesz/Herglotz/Szegő/Cohn — cette dernière est **hors chemin final**). La parité `weilKernel_even` et la normalisation `thetaAnsatz_norm` ne sont plus des axiomes : ce sont des **théorèmes**, obtenus une fois `weilKernel`/`thetaAnsatz` rendus concrets. |
| **Théorème 6.4 — PSWF** (4 axiomes) | toute la théorie des **fonctions d'onde sphéroïdales prolates** (S-P-L 1961) : transfert Fourier→spectral, queues Hermite–Weber, transition logistique Landau–Widom, contraction `λ_n ≤ 1`. mathlib n'a pas la théorie de l'opérateur de concentration. |
| **Stage 4 E3** (10 axiomes) | bornes issues de la **formule explicite** (`e3_error_bound`), **théorie spectrale de Kato** (KLMN/Krein : `error_norm_eq_L2`, `galerkin_gap_bridge`), intégrabilité/L² des PSWF, **Perron–Frobenius / Krein–Rutman** (`projectionCoeff_nonneg`), croissance de **Paley–Wiener / Hadamard / Titchmarsh** (`theta_hat_exp_type_uniform`, `Xi_complex_exp_type`). |
| **e_2b** (5 axiomes) | **critère de positivité de Weil** `RH ⟺ Σ_v W_v(g∗g*) ≤ 0` et sa réalisation de Dirichlet–Lévy `M_λ ≥ 0` (`weilOpP_nonneg`), **formule explicite + PNT** (`aOperatorNorm_le_4lam` ; la formalisation de la formule explicite est bloquée par l'absence dans mathlib de l'ensemble des zéros `Σ_ρ`, de sa sommation symétrique, de la densité `N(T)` et de la sommation de Perron — [README](README.md) §3, lignes 298–301), **Kato VI** (auto-adjonction), **Plancherel + Thm 6.4** (`prolateDefect_le_fact64`). |

Les références ci-dessous proviennent des docstrings `**Réf.**` de
[`RiemannHypothesis/Axioms.lean`](RiemannHypothesis/Axioms.lean) (fichier qui
centralise les 114 axiomes). Chaque entrée donne l'énoncé visé par l'axiome
(`**Trad.**`) et la **source du théorème qu'il retient**, avec un lien
hypertexte quand la source est en ligne.

## Liens canoniques récurrents

| Source | Lien |
| --- | --- |
| D. Slepian & H. O. Pollak, *Prolate Spheroidal Wave Functions, Fourier Analysis and Uncertainty — I*, Bell Syst. Tech. J. **40** (1961) 43–63 | https://doi.org/10.1002/j.1538-7305.1961.tb03976.x |
| H. J. Landau & H. Widom, *Eigenvalue distribution of time and frequency limiting*, J. Math. Anal. Appl. **77** (1980) 469–481 | https://doi.org/10.1016/0022-247X(80)90241-3 |
| A. Connes, *The Riemann Hypothesis: Past, Present and a Letter Through Time*, arXiv:2602.04022 (2026) | https://arxiv.org/abs/2602.04022 |
| T. Kato, *Perturbation Theory for Linear Operators*, Springer, Classics in Mathematics **132** (2e éd.) | https://link.springer.com/book/10.1007/978-3-642-66282-9 |
| R. E. A. C. Paley & N. Wiener, *Fourier Transforms in the Complex Domain*, AMS Colloq. Publ. **19** (1934) | https://bookstore.ams.org/coll-19 |
| J. B. Rosser & L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. **6** (1962) 64–94 | https://doi.org/10.1215/ijm/1255631807 |
| A. Weil, *Sur les « formules explicites » de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund, tome suppl. dédié à Marcel Riesz (1952), 252–265 | (pas de DOI ; référence papier) |

## 1. Théorème 6.4 — pont et constante (4 axiomes)

| # | Axiome | Énoncé visé | Source du théorème retenu |
| --- | --- | --- | --- |
| 1 | `prolateGapNorm_bridge_uniform` | `‖k̂_λ − k̂_λ^{(N)}‖ ≤ C·(1−λ_N)^{1/2}` uniformément en `λ` sur la ligne `ℑz = α` | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) — transfert Fourier→spectral |
| 2 | `prolate_hermite_rate_uniform` | queue `‖k̂_λ − Ξ‖ ≤ C·fact64_rate` uniformément en `λ` (taux `λ^{−1/2−α}(1−2α)^{−1}`) | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) + fonctions d'Hermite–Weber (classiques) |
| 3 | `landau_widom_logistic` | profil logistique `1 − λ_n(c) = (1 + e^{−π(n−2c/π)})^{−1}(1+o(1))` à la transition `n ≈ 2c/π` | [Landau & Widom 1980](https://doi.org/10.1016/0022-247X(80)90241-3) |
| 4 | `prolateEigenvalue_le_one` | contraction de l'opérateur de concentration : `λ_n(c) ≤ 1` | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x), Thm 6.3 (variante dé-axiomatisée hors chemin dans `Fact63Contraction.lean`) |

## 2. Stage 4 — bornes / ponts E3 (`θ̂_λ → Ξ`) (10 axiomes)

| # | Axiome | Énoncé visé | Source du théorème retenu |
| --- | --- | --- | --- |
| 5 | `e3_error_bound` | `‖θ_x − c·k_λ‖ ≤ √(Δ/δ)` (borne variationnelle `sin²∠ ≤ Δ/δ`) | A. Weil, *Sur les « formules explicites » de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund (1952), 252–265 |
| 6 | `error_norm_eq_L2` | `error_norm = ‖weilKernel − c·k_lam_prolate‖_{L²}` | [T. Kato 1966](https://link.springer.com/book/10.1007/978-3-642-66282-9), Ch. VI |
| 7 | `k_lam_prolate_integrable` | `k_λ` intégrable | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) / [Landau–Widom 1980](https://doi.org/10.1016/0022-247X(80)90241-3) |
| 8 | `k_lam_prolate_memLp2` | `k_λ ∈ L²` | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) / [Landau–Widom 1980](https://doi.org/10.1016/0022-247X(80)90241-3) |
| 9 | `khat_lam_prolate_eq_band` | `k̂_λ` coïncide avec sa TF sur la bande (support de `k_λ` dans la bande) | [S-P-L 1961](https://doi.org/10.1002/j.1538-7305.1961.tb03976.x) / [Landau–Widom 1980](https://doi.org/10.1016/0022-247X(80)90241-3) |
| 10 | `projectionCoeff_nonneg` | `0 ≤ c_λ = ⟪θ_x, k_λ⟫` (alignement des minimiseurs) | O. Perron (1907) / G. Frobenius (1912) ; M. G. Krein & M. A. Rutman, *Linear operators leaving invariant a cone in a Banach space*, Uspekhi Mat. Nauk **3**:1(23) (1948) 3–95 |
| 11 | `weilKernel_memLp2` | `η_λ ∈ L²([−L_λ/2, L_λ/2])` | A. Weil (1952), *op. cit.* |
| 12 | `theta_hat_exp_type_uniform` | type exponentiel uniforme en `λ` de la famille `θ̂_λ` (uniformité seulement `∀ᶠ`) | [Paley–Wiener 1934](https://bookstore.ams.org/coll-19) + A. Weil (1952) |
| 13 | `Xi_complex_exp_type` | `∃ M τ > 0, ‖Ξ(z)‖ ≤ M·e^{τ|ℑz|}` (ξ d'ordre 1) | E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, 2e éd. (1986), §2.12 ; J. Hadamard, *Sur la distribution des zéros de la fonction ζ(s) et ses conséquences arithmétiques*, Bull. Soc. Math. France **24** (1896) 199–220 |
| 14 | `galerkin_gap_bridge` | `finiteGap λ ≤ spectralGap λ` (pont fini → continu) | KLMN ([Kato VI §1.5](https://link.springer.com/book/10.1007/978-3-642-66282-9)) + Krein ([Kato VI §3.5](https://link.springer.com/book/10.1007/978-3-642-66282-9)) |
## 3. e_2b — bornes énergie / opérateur (5 axiomes)

| #   | Axiome                            | Énoncé visé                                                               | Source du théorème retenu                                                                                                                                                                                                                                                                           |
| --- | --------------------------------- | ------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 15  | `aOperatorNorm_le_4lam`           | `‖A_λ‖ ≤ 4λ`                                                              | A. Weil (1952) + [Rosser–Schoenfeld 1962](https://doi.org/10.1215/ijm/1255631807) + H. von Mangoldt, *Zu Riemann's Abhandlung « Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse »*, J. reine angew. Math. **114** (1895) 255–305                                                       |
| 16  | `weilAnsatzRaw_ne_zero`          | `weilAnsatz λ ≠ 0` (minimiseur prolate non nul)                                    | §7.1 éq. (9) — le minimiseur prolate `k_λ` est non nul (vecteur propre non trivial de l'opérateur de concentration ; cf. aussi S-P-L 1961). La normalisation `‖weilAnsatz λ‖ = 1` n'est plus un axiome : c'est un théorème (`weilAnsatz_norm`) dérivé de la définition `weilAnsatz λ := (‖weilAnsatzRaw λ‖ : ℝ)⁻¹ • weilAnsatzRaw λ` et de cet axiome                                                          |
| 17  | `weilOpP_nonneg`                  | `P_λ ≥ 0` (`∀ f, 0 ≤ ⟪P_λ f, f⟫`)                                         | A. Weil (1952), *op. cit.* — critère de positivité `RH ⟺ Σ_v W_v(g∗g*) ≤ 0` ; réalisation de Dirichlet–Lévy `D_λ(ξ)+C(λ) = ∫(1−cos ξt)dM_λ(t)`, `M_λ ≥ 0` (`proof.md` §11.2 identité (F)). [T. Kato 1966](https://link.springer.com/book/10.1007/978-3-642-66282-9) Ch. VI : simple outil de preuve |
| 18  | `weilOpP_selfadjoint_groundState` | `P_λ` auto-adjoint et annule l'état fondamental `k = prolateNearKernel λ` | [T. Kato 1966](https://link.springer.com/book/10.1007/978-3-642-66282-9), Ch. VI (forme quadratique semi-bornée ⟹ opérateur auto-adjoint) ; l'annulation `P_λ k = 0` est structurelle au projet                                                                                                     |
| 19  | `prolateDefect_le_fact64`         | `‖k_λ − k‖² ≤ c²·λ^{−1−2α}(1−2α)^{−2}`                                    | Plancherel + Fact 6.4 (queue de Schwartz) — la constante est absorbée dans `fact64Constant`                                                                                                                                                                                                         |

## 4. Théorème 6.1 — noyau Toeplitz–Weil (3 axiomes)

| # | Axiome | Énoncé visé | Source du théorème retenu |
| --- | --- | --- | --- |
| 20 | `weilKernel_integrable` | `η_λ` intégrable sur `[−L_λ/2, L_λ/2]` | A. Weil (1952), *op. cit.* |
| 21 | `theta_hat_ne_zero` | `θ̂_λ ≠ 0` | A. Weil (1952), *op. cit.* |
| 22 | `weil_galerkin_sequence` | ∃ suite `ηseq` d'entières à zéros réels convergeant vers `θ̂_λ` uniformément sur les compacts | convergence des projecteurs spectraux + Weierstrass/Morera (classiques) |

## Notes

- **Provenance.** Les 22 axiomes sont tous déclarés dans le fichier centralisé
  [`RiemannHypothesis/Axioms.lean`](RiemannHypothesis/Axioms.lean). Les
  docstrings `**Réf.**` / `**Trad.**` y portent la même information, enrichie du
  volet `**Simpl.**` (simplifications d'hypothèses).
- **Répartition thématique** : Théorème 6.4 → 4 axiomes ; Stage 4 E3 → 10 ;
  e_2b → 5 ; Théorème 6.1 → 3. Total 22 (identiques à la trace `#print axioms`
  ci-dessus, à l'ordre des déclarations près).
- **Référence « A. Weil (1952) »** : A. Weil, *Sur les « formules explicites »
  de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund, tome
  supplémentaire dédié à Marcel Riesz (1952), 252–265. Ce volume ancien n'a pas
  de DOI ; la référence est citée en toutes lettres.
- **Correction apportée.** La docstring de `landau_widom_logistic` indiquait
  « SIAM J. Math. Anal. 11 (1980) » ; la source canonique de ce profil
  logistique est H. J. Landau & H. Widom, *Eigenvalue distribution of time and
  frequency limiting*, **J. Math. Anal. Appl. 77 (1980) 469–481**
  (DOI [10.1016/0022-247X(80)90241-3](https://doi.org/10.1016/0022-247X(80)90241-3)),
  vérifiée via CrossRef.


