#!/usr/bin/env bash
# =============================================================================
# 01_build.sh — Étape 1 : recompiler le projet proprement (`lake build`)
#
#   - lance `lake build` dans $LEAN_PROJECT_DIR
#   - exige un code de retour 0
#   - vérifie l'absence de l'avertissement `declaration uses 'sorry'`
#
# Lancement (depuis n'importe où) :
#   bash /home/ber/.cline/data/workspaces/chat/lean_audit_rieman/01_build.sh
#
# Sortie : logs/01_build.log   —   code de sortie 0 = OK, 1 = échec.
# =============================================================================
set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=config.env
. "$SCRIPT_DIR/config.env"

: "${LEAN_PROJECT_DIR:?LEAN_PROJECT_DIR manquant dans config.env}"

LOG_DIR="$SCRIPT_DIR/logs"
mkdir -p "$LOG_DIR"
LOG="$LOG_DIR/01_build.log"

echo "=== 01_build.sh — lake build ==="
echo "Projet  : $LEAN_PROJECT_DIR"
echo "Journal : $LOG"
echo

if [ ! -f "$LEAN_PROJECT_DIR/lakefile.lean" ] && [ ! -f "$LEAN_PROJECT_DIR/lakefile.toml" ]; then
  echo "[ERREUR] Aucun lakefile trouvé dans : $LEAN_PROJECT_DIR"
  echo "RESULTAT: ECHEC"
  exit 1
fi

cd "$LEAN_PROJECT_DIR" || { echo "[ERREUR] cd $LEAN_PROJECT_DIR impossible"; exit 1; }

echo "[1/3] lake build  (sortie complète -> $LOG)"
lake build > "$LOG" 2>&1
build_rc=$?
echo "[1/3] code de retour de 'lake build' : $build_rc"
if [ "$build_rc" -ne 0 ]; then
  echo "[1/3] dernières lignes du journal (erreurs) :"
  tail -n 40 "$LOG"
else
  echo "[1/3] 'lake build' terminé sans erreur."
fi
echo

echo "[2/3] recherche de l'avertissement \"declaration uses 'sorry'\" ..."
sorry_lines="$(grep -n "declaration uses 'sorry'" "$LOG" || true)"
if [ -n "$sorry_lines" ]; then
  sorry_n="$(printf '%s\n' "$sorry_lines" | wc -l | tr -d ' ')"
  echo "  -> TROUVE ($sorry_n occurrence(s)) :"
  printf '%s\n' "$sorry_lines" | head -n 50
  sorry_found=1
else
  echo "  -> aucun 'declaration uses 'sorry''"
  sorry_found=0
fi
echo

echo "[3/3] synthèse"
if [ "$build_rc" -ne 0 ]; then
  echo "RESULTAT: ECHEC (lake build a retourné $build_rc)"
  exit 1
fi
if [ "$sorry_found" -ne 0 ]; then
  echo "RESULTAT: ECHEC (avertissement(s) 'sorry' détecté(s))"
  exit 1
fi
echo "RESULTAT: OK (build propre, code 0, aucun 'sorry')"
exit 0
