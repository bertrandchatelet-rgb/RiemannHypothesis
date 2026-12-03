#!/usr/bin/env bash
# =============================================================================
# 02_axioms.sh — Étape 2 : vérifier les axiomes de chaque théorème (#print axioms)
#
# Pour chaque déclaration listée, imprime ses axiomes et les classe en trois :
#   [OK]      -> uniquement la liste blanche (propext, Classical.choice, Quot.sound)
#   [ATTENDU] -> liste blanche + axiomes nommés du census EXPECTED_AXIOMS
#                (les 26 du chemin de preuve + `xi_no_zero_outside_strip`,
#                cf. docs/axioms-ref.md) : documentés, donc pas une anomalie
#   [ALERTE]  -> tout le reste (axiome inconnu, `sorryAx`, ...)
# STRICT_AXIOM_CHECK=1 (config.env ou environnement) rend anomale toute entrée
# hors liste blanche, y compris les axiomes documentés (`sorryAx` reste fatal).
#
# Lancement :
#   bash .../02_axioms.sh                       # utilise $AXIOM_DECLS (config.env)
#   bash .../02_axioms.sh Module.theoreme ...   # liste passée en argument
#
# Prérequis : le projet doit être compilé (lancer 01_build.sh d'abord).
# Sortie : logs/02_axioms.log  —  code 0 = tout OK, 1 = au moins une anomalie.
# =============================================================================
set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=config.env
. "$SCRIPT_DIR/config.env"

: "${LEAN_PROJECT_DIR:?LEAN_PROJECT_DIR manquant dans config.env}"

LOG_DIR="$SCRIPT_DIR/logs"
mkdir -p "$LOG_DIR"
LOG="$LOG_DIR/02_axioms.log"

if [ "$#" -gt 0 ]; then
  DECLS="$*"
else
  DECLS="$AXIOM_DECLS"
fi

echo "=== 02_axioms.sh — #print axioms ==="
echo "Projet  : $LEAN_PROJECT_DIR"
echo "Import  : $AXIOM_IMPORT_MODULE"
echo "Journal : $LOG"
echo "Déclarations :"
for d in $DECLS; do echo "  - $d"; done
echo

cd "$LEAN_PROJECT_DIR" || { echo "[ERREUR] cd $LEAN_PROJECT_DIR impossible"; exit 1; }

# --- Construction de l'entrée Lean (stdin) et exécution -----------------------
{
  printf 'import %s\n' "$AXIOM_IMPORT_MODULE"
  for d in $DECLS; do
    printf '#print axioms %s\n' "$d"
  done
} | lake env lean --stdin 2>&1 | tee "$LOG"
lean_rc="${PIPESTATUS[1]}"

echo
echo "code de retour de 'lake env lean --stdin' : $lean_rc"
echo

# --- Analyse -----------------------------------------------------------------
allowed="$FOUNDATIONAL_AXIOMS"
expected="$(printf '%s' "${EXPECTED_AXIOMS-}" | tr '\n\t' '  ')"
strict="${STRICT_AXIOM_CHECK:-0}"
anomalies=0
reported=0
expected_decls=0
used_expected=" "

echo "--- Analyse des axiomes (liste blanche : $allowed) ---"

# Le `#print axioms` étale parfois la liste d'axiomes sur plusieurs lignes.
# On recolle d'abord chaque sortie en un enregistrement « nom<TAB>axiomes »
# (axiomes séparés par des virgules, ou NONE s'il n'y en a aucun), puis on
# compare chaque axiome à la liste blanche. Le while tourne dans le shell
# courant (substitution de processus, pas un pipe) pour que les compteurs
# `reported`/`anomalies` se propagent.
while IFS=$'\t' read -r name ax; do
  case "$ax" in
    NONE)
      echo "  [OK]     $name : aucun axiome"
      reported=$((reported + 1))
      ;;
    *)
      bad=""
      att=""
      while IFS= read -r a; do
        a="$(printf '%s' "$a" | sed -e 's/^[[:space:]]*//' -e 's/[[:space:]]*$//')"
        [ -z "$a" ] && continue
        case " $allowed " in
          *" $a "*) continue ;;
        esac
        # `sorryAx` reste une anomalie dans les deux modes.
        if [ "$strict" -eq 0 ] && [ "$a" != "sorryAx" ]; then
          case " $expected " in
            *" $a "*)
              att="$att [$a]"
              case "$used_expected" in
                *" $a "*) : ;;
                *) used_expected="$used_expected$a " ;;
              esac
              continue
              ;;
          esac
        fi
        bad="$bad [$a]"
      done < <(printf '%s\n' "$ax" | tr ',' '\n')
      if [ -n "$bad" ]; then
        echo "  [ALERTE] $name : axiome(s) NON attendu(s) :$bad"
        anomalies=$((anomalies + 1))
      elif [ -n "$att" ]; then
        echo "  [ATTENDU] $name : axiomes nommés documentés uniquement :$att"
        expected_decls=$((expected_decls + 1))
      else
        echo "  [OK]     $name : uniquement axiomes fondationnels -> [$ax]"
      fi
      reported=$((reported + 1))
      ;;
  esac
done < <(awk -f - "$LOG" <<'AWK'
BEGIN { inblock = 0 }
/does not depend on any axioms/ {
  name = $0; sub(/^'/, "", name); sub(/'.*$/, "", name)
  print name "\tNONE"
  next
}
/depends on axioms: \[/ {
  name = $0; sub(/^'/, "", name); sub(/'.*$/, "", name)
  buf = $0; sub(/^.*depends on axioms: \[/, "", buf)
  if (buf ~ /\]/) {
    sub(/\].*/, "", buf)
    print name "\t" buf
  } else {
    inblock = 1
  }
  next
}
inblock {
  buf = buf " " $0
  if ($0 ~ /\]/) {
    inblock = 0
    sub(/\].*/, "", buf)
    print name "\t" buf
  }
}
AWK
)

echo
echo "déclarations analysées : $reported"
if [ "$reported" -eq 0 ]; then
  echo "  (aucune ligne 'depends on axioms' trouvée)"
  echo "  -> vérifiez les noms des déclarations et que le projet est bien compilé."
fi

# --- Erreurs éventuelles (identifiant inconnu, etc.) --------------------------
if grep -q "error:" "$LOG"; then
  echo
  echo "--- ERREURS Lean détectées ---"
  grep -n "error:" "$LOG" | head -n 50
  anomalies=$((anomalies + 1))
fi

# --- Bilan du census ---------------------------------------------------------
n_expected_list="$(printf '%s' "$expected" | wc -w | tr -d ' ')"
n_expected_used="$(printf '%s' "$used_expected" | wc -w | tr -d ' ')"
if [ "$strict" -eq 0 ]; then
  echo
  echo "Axiomes nommés documentés utilisés : $n_expected_used (census EXPECTED_AXIOMS : $n_expected_list entrée(s))"
  [ "$n_expected_used" -gt 0 ] && echo "  -> tous présents au census docs/axioms-ref.md : aucun axiome inattendu."
else
  echo
  echo "Mode strict (STRICT_AXIOM_CHECK=1) : les axiomes documentés comptent comme anomalies."
fi

echo
if [ "$anomalies" -ne 0 ]; then
  echo "RESULTAT: ALERTE ($anomalies anomalie(s) : axiome non attendu ou erreur)"
  exit 1
fi
if [ "$expected_decls" -gt 0 ]; then
  echo "RESULTAT: OK (axiomes fondationnels + $n_expected_used axiome(s) nommé(s) documenté(s), aucun axiome inattendu)"
else
  echo "RESULTAT: OK (toutes les déclarations n'utilisent que des axiomes fondationnels)"
fi
exit 0
