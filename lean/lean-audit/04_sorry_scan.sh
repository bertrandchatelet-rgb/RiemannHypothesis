#!/usr/bin/env bash
# =============================================================================
# 04_sorry_scan.sh — (BONUS, hors demande) scan textuel des `sorry` / `admit`
# dans les sources .lean du projet. Informatif : ne modifie rien.
#
# Lancement :
#   bash /home/ber/.cline/data/workspaces/chat/lean_audit_rieman/04_sorry_scan.sh
#
# Sortie : logs/04_sorry_scan.log  —  code de sortie toujours 0 (informatif).
# =============================================================================
set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=config.env
. "$SCRIPT_DIR/config.env"

: "${LEAN_PROJECT_DIR:?LEAN_PROJECT_DIR manquant dans config.env}"

LOG_DIR="$SCRIPT_DIR/logs"
mkdir -p "$LOG_DIR"
LOG="$LOG_DIR/04_sorry_scan.log"

echo "=== 04_sorry_scan.sh — scan 'sorry'/'admit' (informatif) ==="
echo "Projet  : $LEAN_PROJECT_DIR"
echo "Journal : $LOG"
echo

if [ ! -d "$LEAN_PROJECT_DIR" ]; then
  echo "[ERREUR] dossier introuvable : $LEAN_PROJECT_DIR"
  exit 1
fi

matches="$(grep -rnE '\b(sorry|admit)\b' --include='*.lean' "$LEAN_PROJECT_DIR" || true)"

if [ -n "$matches" ]; then
  printf '%s\n' "$matches" | tee "$LOG"
  n="$(printf '%s\n' "$matches" | wc -l | tr -d ' ')"
  echo
  echo "occurrences trouvées : $n"
  echo "(⚠ inclut les commentaires/docstrings ; indicateur textuel, pas une preuve)"
else
  echo "aucune occurrence de 'sorry'/'admit' trouvée" | tee "$LOG"
fi

echo
echo "RESULTAT: informatif (aucun impact sur les autres scripts)"
exit 0
