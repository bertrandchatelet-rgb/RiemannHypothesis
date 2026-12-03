# `results/` — que faire des résultats de calcul ?

**Réponse courte : aucun résultat de calcul n'est versionné dans ce dépôt, et c'est
délibéré.** On versionne les *générateurs* et les *textes*, pas les sorties.

## 1. Pourquoi aucun fichier de données

1. **Ils ne sont pas des entrées de la preuve.** La preuve est le projet Lean de
   [`../lean/`](../lean/), qui ne lit aucun fichier de données : les constantes dont il a
   besoin sont soit prouvées en arithmétique rationnelle dans le noyau Lean
   (`C3_16t_F1.troncon_certifie`, `ℝ`-libre, hors chemin de preuve), soit nommées comme
   axiomes (`prolateDefect_le_fact64`, `aOperatorNorm_le_4lam`, …).
2. **Ils sont régénérables** — les onze scripts de [`../scripts/numeric/`](../scripts/numeric/)
   affichent leurs marges sur la sortie standard ; un `.csv` figé serait une donnée morte,
   non reliée à son mode de production.
3. **Ils ne sont pas reproductibles octet pour octet** : ce sont des mesures (matrices de
   Galerkin tronquées, N ≈ 40–160) dépendant de la version de numpy/scipy. Un fichier de
   résultats versionné laisserait croire à une reproductibilité qui n'existe pas.
4. Ce qui est réellement reproductible **est** versionné : les sources Lean, les scripts,
   et les journaux d'audit (non versionnés mais régénérables par `lean-audit/run_all.sh`).

## 2. Ce que publie l'article (annexe B) — transcription

Les tableaux ci-dessous sont **transcrits de l'annexe B** de
[`../proof_en_article.pdf`](../proof_en_article.pdf) (version du 2026-12-03). Ils sont
conservés ici pour que le dépôt reste lisible sans ouvrir le PDF ; **en cas de divergence,
le PDF fait foi**. Ils ne sont **pas** régénérés par les scripts de `scripts/numeric/`
(vérifié : les valeurs ci-dessous n'apparaissent dans aucun d'entre eux).

### 2.1 Les cinquante zéros (premiers ≤ 13)

Bornes supérieures des écarts entre les cinquante premiers zéros de la transformée de
Mellin du minimiseur `η` (construit sur les seuls premiers ≤ 13) et les zéros de `ζ(s)` :

```
2.60×10⁻⁵⁵, 4.80×10⁻⁵², 4.44×10⁻⁵⁰, 3.90×10⁻⁴⁷, 7.59×10⁻⁴⁶, 1.13×10⁻⁴³,
1.07×10⁻⁴¹, 1.27×10⁻⁴⁰, 4.40×10⁻³⁸, 4.25×10⁻³⁷, 5.87×10⁻³⁶, 3.24×10⁻³⁴,
2.45×10⁻³², 9.02×10⁻³², 5.14×10⁻³⁰, 7.04×10⁻²⁹, 6.48×10⁻²⁸, 4.97×10⁻²⁷,
5.86×10⁻²⁵, 3.77×10⁻²⁴, 1.04×10⁻²³, 3.53×10⁻²², 3.04×10⁻²¹, 5.66×10⁻²⁰,
1.42×10⁻¹⁹, 2.20×10⁻¹⁸, 6.32×10⁻¹⁷, 1.42×10⁻¹⁶, 4.34×10⁻¹⁶, 4.47×10⁻¹⁵,
7.02×10⁻¹⁴, 3.82×10⁻¹³, 6.00×10⁻¹³, 4.26×10⁻¹¹, 1.11×10⁻¹⁰, 1.96×10⁻¹⁰,
5.21×10⁻¹⁰, 2.05×10⁻⁹, 3.42×10⁻⁸, 2.11×10⁻⁷, 2.24×10⁻⁷, 5.96×10⁻⁷,
5.78×10⁻⁶, 1.41×10⁻⁴, 5.56×10⁻⁴, 7.21×10⁻⁴, 3.15×10⁻⁴, 2.09×10⁻²,
3.14×10⁻³, 2.13×10⁻³.
```

### 2.2 L'écart spectral (secteur pair, projeté sur les contraintes de Mellin)

| λ | ε₀ | ε₁ | gap(λ) |
| --- | --- | --- | --- |
| 5 | +1.279 | +2.172 | 0.8931 |
| 10 | +2.179 | +2.413 | 0.2349 |
| 20 | +0.228 | +2.031 | 1.802 |
| 50 | −9.683 | −1.845 | 7.838 |
| 100 | −32.198 | −10.709 | 21.49 |
| 200 | −87.902 | −32.879 | 55.02 |
| 400 | −164.08 | −30.739 | 133.3 |

Le gap **croît** avec `λ` pour `λ ≥ 14` (pente log-log ≈ +1.4) ; un creux local
`gap(12) ≈ 9.9 × 10⁻³` est le minimum sur `[2, 400]`. Ces mesures portent sur des
matrices de Galerkin tronquées (N = 40–60) et sont **diagnostiques, non probantes** ; la
borne uniforme est le lemme 8.7 de l'article.

### 2.3 Ancrages numériques de l'étape (a′)

À `λ = 50` (cadre non contraint) : `c₀ = +7.01`, `c₁ = +1.96`, `|c₀|² = 49.1 < 84.5 =
(μ₁−μ₀)/2` — la condition de Krein du lemme 8.2 est satisfaite avec une marge confortable.

## 3. Le seul résultat numérique *prouvé* du dépôt

Il ne vit pas ici mais dans le noyau Lean : `C3_16t_F1.troncon_certifie`
(`lean/RiemannHypothesis/C3_16t_F1_troncon.lean`, **hors chemin de preuve**) établit en
arithmétique rationnelle que `f(x(40000)) ≤ 373/70 = 5,3285714…`, contre
`f(x(40000)) ≈ 5,2460599`. C'est une certification exacte, pas une mesure — d'où son
absence de ce dossier.

## 4. Si vous voulez ajouter des résultats

Le critère est simple : n'ajoutez un fichier de données que si (i) un script du dépôt le
régénère, et (ii) une comparaison automatique échoue quand il diverge. Dans ce cas,
mettez le `.csv` ici, le générateur dans `scripts/numeric/`, et une cible de vérification.
