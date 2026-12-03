#!/usr/bin/env bash
# =============================================================================
# 03_leanchecker.sh — Étape 3 : vérificateur de noyau indépendant (leanchecker)
#
# Rejoue la vérification de type des modules compilés (.olean) dans un noyau
# indépendant, ce qui écarte tout contournement par métaprogrammation
# (elab, macros, modification d'environnement en mémoire).
#
# Interface du toolchain v4.34.0-rc2 :
#   leanchecker [--fresh] [-v|--verbose] <module>
#     - sans argument : vérifie tout le projet courant (module du lake-manifest)
#     - <module>      : vérifie tout module dont le nom COMMENCE par <module>
#     - --fresh       : UN SEUL module EXACT ; rejoue aussi ses imports dans un
#                       environnement vierge (standard des audits formels)
#
# Lancement :
#   bash .../03_leanchecker.sh                              # via config.env
#   bash .../03_leanchecker.sh RiemannHypothesis.Hurwitz    # module(s) en argument
#
# Prérequis : avoir lancé 01_build.sh (les .olean doivent exister).
# Sortie : logs/03_leanchecker.log  —  code 0 = accepté par le noyau.
# =============================================================================
set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=config.env
. "$SCRIPT_DIR/config.env"

: "${LEAN_PROJECT_DIR:?LEAN_PROJECT_DIR manquant dans config.env}"

LOG_DIR="$SCRIPT_DIR/logs"
mkdir -p "$LOG_DIR"
LOG="$LOG_DIR/03_leanchecker.log"
: > "$LOG"

if [ "$#" -gt 0 ]; then
  MODULES="$*"
  FRESH_MODULES=""
else
  MODULES="$LEANCHECKER_MODULES"
  FRESH_MODULES="$LEANCHECKER_FRESH_MODULES"
fi

echo "=== 03_leanchecker.sh — vérificateur de noyau ==="
echo "Projet  : $LEAN_PROJECT_DIR"
echo "Journal : $LOG"
echo

cd "$LEAN_PROJECT_DIR" || { echo "[ERREUR] cd $LEAN_PROJECT_DIR impossible"; exit 1; }

overall=0

run_check () {
  # $1 = libellé ; $2.. = arguments passés à leanchecker
  local label="$1"; shift
  echo "--- $label : lake env leanchecker $* ---"
  printf '### %s : lake env leanchecker %s\n' "$label" "$*" | tee -a "$LOG"
  lake env leanchecker "$@" 2>&1 | tee -a "$LOG"
  local rc="${PIPESTATUS[0]}"
  printf '### code de sortie : %s\n' "$rc" | tee -a "$LOG"
  echo "    code de sortie (echo \$?) : $rc"
  if [ "$rc" -ne 0 ]; then
    overall=1
    echo "    -> ECHEC (noyau : rejet ou erreur)"
  else
    echo "    -> OK (silencieux, code 0)"
  fi
}

# (a) mode par module (préfixe)
for m in $MODULES; do
  [ -z "$m" ] && continue
  run_check "module" "$m"
  echo
done

# (b) mode strict --fresh (un seul module exact par invocation)
for m in $FRESH_MODULES; do
  [ -z "$m" ] && continue
  run_check "--fresh" --fresh "$m"
  echo
done

# Indice si les .olean n'existent pas encore.
if grep -qE "does not exist|Could not find any oleans" "$LOG"; then
  echo "[INDICE] Des .olean semblent manquants : lancez d'abord 01_build.sh."
  echo
fi

if [ "$overall" -ne 0 ]; then
  echo "RESULTAT: ECHEC (au moins un module rejeté par le noyau, ou erreur)"
  exit 1
fi
echo "RESULTAT: OK (leanchecker a accepté tous les modules, code 0)"
exit 0
