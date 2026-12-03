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

## 1. Vérification Lean

### `lean_verifier.py` — bibliothèque autonome

Une centaine de lignes, sans dépendance hors bibliothèque standard. Elle expose
`verify_lean_theorem(...)`, qui écrit une sonde temporaire `.verify_probe.lean` dans le
projet,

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

## 2. Contrôles numériques

Voir [`numeric/README.md`](numeric/README.md). Ces scripts reproduisent les marges
numériques de l'article ; ils sont **documentaires** et ne sont **pas** des preuves.

## 3. Ce qui n'est délibérément pas ici

| Écarté | Pourquoi |
| --- | --- |
| `converse.py`, `converse_dual*.py` (≈ 780 KB) | orchestrateur LLM de l'atelier de preuve (appels d'API, graphe de rôles) : outil de production privé, sans rapport avec le résultat, impossible à exécuter sans clés et sans les données d'entrée. |
| `tools/generer_index_demandes.py`, `tools/diag_memoire.py` | indexation RAG et diagnostics machine de l'atelier. |
| `validate_*.py`, `*.sage` (racine de l'atelier) | ébauches jetables, redondantes avec `scripts/numeric/` (certaines importent `airy` sans l'importer, ou intègrent une queue divergente). Les versions retenues dans `numeric/` sont celles citées par l'article. |
| `*.venv*`, `.lake/`, `logs/`, `*.bak-*` | artefacts locaux, ignorés par [`.gitignore`](../.gitignore). |
