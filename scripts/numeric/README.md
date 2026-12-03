# `scripts/numeric/` — recoupements numériques de l'article (annexe C)

Ces onze scripts sont les **copies verbatim** des scripts cités par l'annexe C de
l'article (`proof_en_article.pdf`), où ils sont décrits comme vivant dans `connes/`
(le répertoire de travail de l'auteur). Ils ont été copiés octet pour octet ; les
empreintes ci-dessous permettent de vérifier la correspondance.

> ⚠️ **Ils ne font pas partie de la preuve.** L'annexe C le dit explicitement : ils
> « re-check the numerical margins […] *after* the analytic arguments are complete ».
> Ce sont des recoupements (souvent des mesures sur des matrices de Galerkin tronquées,
> N ≈ 40–160), pas des démonstrations. La seule preuve est le projet Lean de
> [`../../lean/`](../../lean/), dont l'état axiomatique est audité par
> [`../../lean/lean-audit/`](../../lean/lean-audit/).

## Les onze scripts

| Script | Rôle (annexe C) | Durée mesurée | Code |
| --- | --- | --- | --- |
| `test_annexe_E.py` | identités de §E.3 (`L5.1`–`L5.3`, zéros réels de `P`) ; contre-exemple `--routeA` | < 1 s | 0 |
| `explore_a_ctx.py` | test à grand `N` de `A_λ + C(λ)I ≥ 0` ; test de trace | 3 s | 0 |
| `verif_routes.py` | comparaison de secteurs, simplicité de `μ₁`, condition de Krein (`c₁`) | 33 s | 0 |
| `decay_probe_a.py` | décroissance des coefficients sur le secteur projeté | 35 s | 0 |
| `c1_probe_a.py` | sonde `c₁` (N = 160) pour la condition de Krein | 36 s | 0 |
| `check_sign_a.py` | signe du fondamental de `A_λ^spec` | 37 s | 0 |
| `test_parite.py` | test de parité `ε₀⁺` vs `ε₀⁻` | 43 s | 0 |
| `check_fact64_interval_enclosure.py` | encadrement par intervalles des constantes du théorème 6.4 (couches A/B, `(C1)`–`(C5)`, `(CN1)`–`(CN3)`) | 49 s | 0 |
| `verif_pistes_critique.py` | vérifications numériques de P1, P2, P3 | 2 min 02 s | 0 |
| `verif_tout.py` | tous les points bloquants | 2 min 37 s | 0 |
| `verif_a.py` | identité de Dirichlet–Lévy (identité (F) de la formule explicite) | **long** (> 9 min à l'arrêt de la mesure ; plusieurs dizaines de minutes) | — |

Durées mesurées le 2026-12-03 sur une machine unique (Python 3.14.4, numpy 2.x,
scipy 1.16.3, mpmath 1.3.0), les onze scripts lancés en parallèle : elles sont
**indicatives** et dépendent de la machine. `verif_a.py` est le seul à ne pas rendre la
main rapidement ; il est aussi le module dont dépendent `verif_routes.py`,
`verif_tout.py`, `verif_pistes_critique.py` et `c1_probe_a.py` (imports `from verif_a import …`).

## Empreintes (traçabilité)

| Script | `sha256` (12 premiers caractères) |
| --- | --- |
| `c1_probe_a.py` | `f75f1279172e` |
| `check_fact64_interval_enclosure.py` | `32b2e78e2261` |
| `check_sign_a.py` | `ef20677137fd` |
| `decay_probe_a.py` | `554d79226b5a` |
| `explore_a_ctx.py` | `07c11a7ceb86` |
| `test_annexe_E.py` | `7fe23edfdc96` |
| `test_parite.py` | `3e5e69f2938c` |
| `verif_a.py` | `2d0cfc609a31` |
| `verif_pistes_critique.py` | `9b83cdd7a166` |
| `verif_routes.py` | `90f891b699ee` |
| `verif_tout.py` | `bc6eb04c2e28` |

## Exécution

```bash
python3 -m pip install -r scripts/numeric/requirements.txt

cd scripts/numeric
python3 check_fact64_interval_enclosure.py     # ~50 s, affiche un rapport (C1)-(C5)
python3 verif_routes.py --help                 # options propres à chaque script
```

Les scripts s'importent entre eux (`from verif_a import …`) : **lancez-les depuis ce
répertoire**, ou ajoutez-le à `PYTHONPATH`. Ils écrivent leur rapport sur la sortie
standard et **ne produisent aucun fichier de données** — c'est pourquoi le dépôt ne
contient pas de résultats de calcul versionnés (voir [`../../results/README.md`](../../results/README.md)).

`verif_a.py` émet des `SyntaxWarning` (« `\i` is an invalid escape sequence ») dus à des
docstrings LaTeX non brutes : c'est cosmétique, conservé tel quel pour rester identique
à la version citée par l'article.
