# `scripts/` — outillage de vérification et de contrôle numérique

Ce dossier contient les deux seules familles de scripts Python du dépôt. Elles sont
volontairement séparées, parce qu'elles n'ont ni le même statut logique ni les mêmes
dépendances.

| Emplacement | Rôle | Prérequis |
| --- | --- | --- |
| `scripts/` (ce dossier) | vérification **formelle** du projet Lean (`#check @`, `#print axioms`) | Python ≥ 3.10 + `lake` / `lean` |
| [`scripts/numeric/`](numeric/) | recoupements **numériques** cités par l'article (annexe C) | `numpy`, `scipy`, `mpmath` |

Aucun script de ce dossier n'est une entrée de la preuve : la preuve est le projet Lean
de [`../lean/`](../lean/). Les scripts servent à **auditer** le résultat, pas à le produire.

S'y ajoute `publish.sh` (Bash), qui n'a rien à voir avec la preuve : c'est l'outil de
**publication** du dépôt (§2).

## 1. Vérification Lean

### `lean_verifier.py` — bibliothèque autonome

Une centaine de lignes, sans dépendance hors bibliothèque standard. Elle expose
`verify_lean_theorem(...)`, qui écrit une sonde temporaire **unique**
(`.verify_probe_*.lean`, via `tempfile.mkstemp`, pour que deux vérifications concurrentes ne
se marchent pas dessus) dans le projet,

```lean
import <module>
#check @<theorem>
#print axioms <theorem>
```

l'élabore avec `lake env lean`, puis renvoie un `LeanReport` (`valid`, `status`,
`check_output`, `declared_axioms`, `reasons`). Un théorème est **VALIDE** si et seulement
si la sonde compile sans erreur **et** ne mentionne pas `sorryAx` — c'est-à-dire si sa
preuve est complète.

### `verify_theorem.py` — interface en ligne de commande

```bash
# Le théorème principal du projet (valeurs par défaut)
python3 scripts/verify_theorem.py

# Un module et un théorème quelconques
python3 scripts/verify_theorem.py \
    --module RiemannHypothesis.RayleighRitz \
    --theorem RayleighRitz.bound

# Sans recompiler (le module doit déjà être compilé)
python3 scripts/verify_theorem.py --module RiemannHypothesis.Hurwitz \
    --theorem Hurwitz.hurwitz_real_zeros_of_uniform --no-build

# En imposant l'énoncé attendu (garde-fou anti-dérive de signature)
python3 scripts/verify_theorem.py --module RiemannHypothesis.RayleighRitz \
    --theorem RayleighRitz.bound --expect-signature '@RayleighRitz.bound : ∀ {H : Type u_1} …'
```

Options complètes : `--module`, `--theorem`, `--project`, `--expect-signature`,
`--no-build`, `--timeout`, `-h`. La racine du projet Lean est **résolue relativement au
script** (`<dépôt>/lean`), donc les commandes ci-dessus fonctionnent depuis n'importe quel
répertoire courant ; `--project` permet de pointer ailleurs.

Exemple de sortie (mesurée sur ce dépôt) :

```
Module             : RiemannHypothesis.RayleighRitz
Theoreme           : RayleighRitz.bound
Statut             : VALID | valide : True
Signature          : @RayleighRitz.bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] …
Axiomes            : 'RayleighRitz.bound' depends on axioms: [propext, Classical.choice, Quot.sound]

RESULTAT: VALIDE (preuve complete : aucune dependance a `sorryAx`)
```

Codes de sortie : `0` = VALIDE (et signature conforme si `--expect-signature` est donné) ;
`1` = INVALIDE, `lake build` en échec, ou signature non conforme ; `2` = `--project` ne
pointe pas sur un projet Lean.

> ℹ️ Pour l'audit **global** (compilation complète, censée des axiomes du théorème final,
> `sorry`-scan sur tous les fichiers, `leanchecker` indépendant), utiliser plutôt
> [`../lean/lean-audit/run_all.sh`](../lean/lean-audit/run_all.sh).

## 2. Publication

Ce dépôt de travail a son propre historique, sans rapport avec celui du dépôt public qui
l'héberge : les matériaux sont publiés dans le **sous-dossier** `RiemanHypothesis/` de
[`bertrandchatelet-rgb/ia`](https://github.com/bertrandchatelet-rgb/ia), c'est-à-dire l'URL
citée par l'annexe D de l'article. Pousser `main` d'ici vers `ia` serait donc rejeté
(historiques non liés) — d'où le script :

```bash
scripts/publish.sh            # exporte HEAD, commite et pousse dans ia/RiemanHypothesis
scripts/publish.sh -n         # simulation : commit local + `git push --dry-run`
scripts/publish.sh -h         # options (-r remote, -b branche, -s sous-dossier, -m message…)
```

Il refuse de travailler si l'arbre local est sale (on publie un commit, pas un état de
travail), exporte **uniquement les fichiers suivis** via `git archive HEAD` — donc jamais
`.lake/`, `__pycache__/` ni `*.olean`, avec un contrôle explicite — commite dans un clone de
travail jetable (`${TMPDIR:-/tmp}/rieman-publish`, réutilisé et remis à niveau), pousse, puis
**vérifie** que la référence distante pointe bien sur le commit envoyé.

## 3. Contrôles numériques

Voir [`numeric/README.md`](numeric/README.md). Ces scripts reproduisent les marges
numériques de l'article ; ils sont **documentaires** et ne sont **pas** des preuves.

## 4. Ce qui n'est délibérément pas ici

| Écarté | Pourquoi |
| --- | --- |
| `converse.py`, `converse_dual*.py` (≈ 780 KB) | orchestrateur LLM de l'atelier de preuve (appels d'API, graphe de rôles) : outil de production privé, sans rapport avec le résultat, impossible à exécuter sans clés et sans les données d'entrée. |
| `tools/generer_index_demandes.py`, `tools/diag_memoire.py` | indexation RAG et diagnostics machine de l'atelier. |
| `validate_*.py`, `*.sage` (racine de l'atelier) | ébauches jetables, redondantes avec `scripts/numeric/` (certaines importent `airy` sans l'importer, ou intègrent une queue divergente). Les versions retenues dans `numeric/` sont celles citées par l'article. |
| `*.venv*`, `.lake/`, `logs/`, `*.bak-*` | artefacts locaux, ignorés par [`.gitignore`](../.gitignore). |
