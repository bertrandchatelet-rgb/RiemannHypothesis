#!/usr/bin/env bash
# =============================================================================
# run_all.sh — lance les 3 étapes de l'audit, dans l'ordre :
#   (1) lake build  ->  (2) #print axioms  ->  (3) leanchecker
# Chaque étape écrit son propre journal dans logs/.
#
# Lancement :
#   bash lean-audit/run_all.sh         # depuis la racine du dépôt
# =============================================================================
set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "############ AUDIT LEAN — run_all.sh ############"
echo

echo ">>> ÉTAPE 1/3 : 01_build.sh"
bash "$SCRIPT_DIR/01_build.sh"; rc1=$?
echo

echo ">>> ÉTAPE 2/3 : 02_axioms.sh"
bash "$SCRIPT_DIR/02_axioms.sh"; rc2=$?
echo

echo ">>> ÉTAPE 3/3 : 03_leanchecker.sh"
bash "$SCRIPT_DIR/03_leanchecker.sh"; rc3=$?
echo

echo "############ SYNTHÈSE ############"
printf '  01_build.sh        : code %s\n' "$rc1"
printf '  02_axioms.sh       : code %s\n' "$rc2"
printf '  03_leanchecker.sh  : code %s\n' "$rc3"
echo
echo "Journaux : $SCRIPT_DIR/logs/"
echo "  - 01_build.log"
echo "  - 02_axioms.log"
echo "  - 03_leanchecker.log"

if [ "$rc1" -eq 0 ] && [ "$rc2" -eq 0 ] && [ "$rc3" -eq 0 ]; then
  echo
  echo "RESULTAT GLOBAL: OK (les 3 étapes sont vertes)"
  exit 0
fi
echo
echo "RESULTAT GLOBAL: à examiner (au moins une étape non verte — voir ci-dessus)"
exit 1
