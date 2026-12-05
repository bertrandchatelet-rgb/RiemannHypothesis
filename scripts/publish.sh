#!/usr/bin/env bash
# publish.sh — publie cette révision aux deux endroits où elle doit être :
#
#   1. `bertrandchatelet-rgb/RiemannHypothesis` — maison principale : le projet occupe la
#      racine, un lecteur intéressé par la seule conjecture télécharge ~5 Mo et rien d'autre
#      (l'ancien hébergement, le dépôt `ia`, pèse ~68 Mo avec ses trois autres sous-projets).
#   2. `ia/RiemanHypothesis/` — un renvoi de trois lignes vers (1), et rien de plus : c'est
#      l'URL citée verbatim par l'annexe D de l'article, elle doit continuer à résoudre, mais
#      les matériaux n'y sont plus dupliqués.
#
# Pourquoi un script : on publie un commit, jamais un état de travail. (1) est une poussée
# directe de l'historique local — contenu identique par construction ; (2) doit être
# idempotent, le renvoi est réécrit à l'identique d'une exécution à l'autre et n'est commité
# que s'il change.
#
# Usage :
#   scripts/publish.sh                  # publie aux deux endroits
#   scripts/publish.sh -n               # simulation : deux `git push --dry-run`
#   scripts/publish.sh -m "message"     # message de commit du renvoi personnalisé
#   scripts/publish.sh -p none          # renvoi seulement (dépôt projet non touché)
#   scripts/publish.sh -r none          # dépôt projet seulement (renvoi non touché)
#
# Options :
#   -p URL   dépôt projet   (défaut : git@github.com:bertrandchatelet-rgb/RiemannHypothesis.git)
#   -r URL   dépôt du renvoi (défaut : git@github.com:bertrandchatelet-rgb/ia.git)
#   -b BR    branche        (défaut : main ; vaut pour les deux dépôts)
#   -s SUB   sous-dossier   (défaut : RiemanHypothesis — orthographe de l'annexe D)
#   -d DIR   clone de travail pour le renvoi (défaut : ${TMPDIR:-/tmp}/rieman-publish)
#   -m MSG   message de commit du renvoi (défaut : dérivé du HEAD local)
#   -n       simulation     (aucun octet n'est envoyé aux distants)
#   -x       supprime le clone de travail en cas de succès
#   -h       cette aide
#
# Codes de sortie : 0 = publié (ou rien à publier) ; 1 = erreur ; 2 = arbre local modifié.
set -euo pipefail

PROJECT="git@github.com:bertrandchatelet-rgb/RiemannHypothesis.git"
REMOTE="git@github.com:bertrandchatelet-rgb/ia.git"
BRANCH="main"
SUBDIR="RiemanHypothesis"
WORK="${TMPDIR:-/tmp}/rieman-publish"
MESSAGE=""
DRY_RUN=0
CLEAN=0

die() { local msg="$1" code="${2:-1}"; printf 'publish.sh: %s\n' "$msg" >&2; exit "$code"; }
info() { printf '%s\n' "$*"; }

usage() { awk 'NR>1 && /^#/ {sub(/^# ?/, ""); print; next} NR>1 {exit}' "$0"; exit 0; }

# URL web d'un distant git (ssh, https ou chemin local) : sert au texte du renvoi.
to_https() {
    printf '%s' "$1" \
        | sed -E 's#^git@([^:]+):(.*)$#https://\1/\2#; s#\.git$##; s#^ssh://git@([^/]+)/#https://\1/#'
}

while getopts ':p:r:b:s:d:m:nxh' opt; do
    case "$opt" in
        p) PROJECT="$OPTARG" ;;
        r) REMOTE="$OPTARG" ;;
        b) BRANCH="$OPTARG" ;;
        s) SUBDIR="$OPTARG" ;;
        d) WORK="$OPTARG" ;;
        m) MESSAGE="$OPTARG" ;;
        n) DRY_RUN=1 ;;
        x) CLEAN=1 ;;
        h) usage ;;
        :) die "option -$OPTARG : argument manquant (voir -h)" ;;
        *) die "option inconnue : -$OPTARG (voir -h)" ;;
    esac
done

[ "$PROJECT" = "none" ] && [ "$REMOTE" = "none" ] \
    && die "-p none et -r none : il n'y a plus rien à publier"

command -v git >/dev/null || die "git est introuvable"

# Racine du dépôt local, quel que soit le répertoire courant.
ROOT="$(git -C "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)" rev-parse --show-toplevel)" \
    || die "ce script doit être versionné dans un dépôt git"

# On publie HEAD, jamais l'arbre de travail : un arbre sale donnerait une publication
# qui ne correspond à aucun commit local.
if [ -n "$(git -C "$ROOT" status --porcelain)" ]; then
    git -C "$ROOT" status --short >&2
    die "l'arbre de travail n'est pas propre : commitez (ou remisez) avant de publier" 2
fi

[ -n "$SUBDIR" ] || die "sous-dossier cible vide"
case "$SUBDIR" in
    .|..|*/*) die "sous-dossier invalide : '$SUBDIR' (un seul niveau attendu)" ;;
esac

SHA="$(git -C "$ROOT" rev-parse --short HEAD)"
SUBJECT="$(git -C "$ROOT" log -1 --format=%s)"
[ -n "$MESSAGE" ] || MESSAGE="RiemanHypothesis: point to the standalone repository ($SHA)"

# Identité du commit publié : celle du commit local. On ne dépend donc pas d'une `user.email`
# globale, souvent absente sur une machine de calcul.
AUTHOR_NAME="$(git -C "$ROOT" log -1 --format=%an)"
AUTHOR_EMAIL="$(git -C "$ROOT" log -1 --format=%ae)"
[ -n "$AUTHOR_NAME" ] && [ -n "$AUTHOR_EMAIL" ] \
    || die "le commit $SHA n'a pas d'auteur identifiable"

# --- 1. dépôt projet : poussée directe de l'historique local -----------------
if [ "$PROJECT" = "none" ]; then
    info "→ dépôt projet : ignoré (-p none)"
else
    info "→ dépôt projet : $PROJECT ($BRANCH)"
    if [ "$DRY_RUN" -eq 1 ]; then
        git -C "$ROOT" push --dry-run "$PROJECT" "HEAD:refs/heads/$BRANCH" \
            || die "push (simulation) impossible vers $PROJECT — dépôt créé ? clé autorisée ?"
    else
        git -C "$ROOT" push --quiet "$PROJECT" "HEAD:refs/heads/$BRANCH" \
            || die "push impossible vers $PROJECT — dépôt créé ? clé autorisée ?"
        PROJECT_HEAD="$(git -C "$ROOT" ls-remote "$PROJECT" "refs/heads/$BRANCH" | cut -f1)"
        [ "$PROJECT_HEAD" = "$(git -C "$ROOT" rev-parse HEAD)" ] \
            || die "le dépôt projet ne pointe pas sur $SHA ($PROJECT_HEAD)"
    fi
fi

# --- 2. renvoi dans `ia/<SUBDIR>` -------------------------------------------
if [ "$REMOTE" = "none" ]; then
    info "→ renvoi : ignoré (-r none)"
    [ "$CLEAN" -eq 1 ] && rm -rf "$WORK"
    exit 0
fi

if [ -d "$WORK/.git" ]; then
    info "→ clone de travail existant : $WORK"
    git -C "$WORK" fetch --quiet --depth 1 origin "$BRANCH" \
        || die "fetch impossible depuis $REMOTE (clé SSH autorisée ? URL correcte ?)"
else
    info "→ clonage de $REMOTE dans $WORK"
    rm -rf "$WORK"
    git clone --quiet --depth 1 --branch "$BRANCH" "$REMOTE" "$WORK" \
        || die "clonage impossible depuis $REMOTE (clé SSH autorisée ? URL correcte ?)"
fi
git -C "$WORK" checkout --quiet -B "$BRANCH" FETCH_HEAD 2>/dev/null \
    || git -C "$WORK" reset --quiet --hard "origin/$BRANCH"

# Les matériaux ne sont plus dupliqués ici : on retire ce que le miroir contenait et on
# réécrit un renvoi. Texte sans date ni numéro de commit, pour que deux exécutions
# successives produisent exactement le même fichier (donc aucun commit inutile).
PROJECT_URL="$(to_https "$PROJECT")"
git -C "$WORK" rm -rq --ignore-unmatch -- "$SUBDIR" || true
rm -rf "${WORK:?}/${SUBDIR:?}"
mkdir -p "$WORK/$SUBDIR"
cat > "$WORK/$SUBDIR/README.md" <<EOF
# Moved

*The Connes approach to the Riemann Hypothesis: a conditional reduction to the real-zeros
theorem* — the Lean 4 formalization, its tooling, the article PDF and the accompanying notes —
now lives in its own repository:

<${PROJECT_URL}>

This directory exists only so that the URL cited in Appendix D of earlier versions of the
article keeps resolving; everything needed to build, verify and read the proof is over there.
EOF

git -C "$WORK" add -A -- "$SUBDIR"

if git -C "$WORK" diff --cached --quiet; then
    info "rien à publier dans $REMOTE : le renvoi est déjà à jour"
    [ "$CLEAN" -eq 1 ] && rm -rf "$WORK"
    exit 0
fi
info "→ renvoi à publier :"
git -C "$WORK" diff --cached --stat | tail -n 4
git -C "$WORK" -c user.name="$AUTHOR_NAME" -c user.email="$AUTHOR_EMAIL" \
    commit --quiet -m "$MESSAGE"
info "→ commit : $(git -C "$WORK" log -1 --format='%h %an <%ae> — %s')"

# Invariant : dans ce sous-dossier, il ne reste que le renvoi.
STUB="$(git -C "$WORK" ls-tree -r --name-only HEAD -- "$SUBDIR")"
[ "$STUB" = "$SUBDIR/README.md" ] \
    || die "$SUBDIR devrait ne contenir que README.md (trouvé : ${STUB:-rien})"

if [ "$DRY_RUN" -eq 1 ]; then
    git -C "$WORK" push --dry-run origin "HEAD:$BRANCH"
    info "simulation terminée : rien n'a été poussé"
    [ "$CLEAN" -eq 1 ] && rm -rf "$WORK"
    exit 0
fi
git -C "$WORK" push origin "HEAD:$BRANCH"

LOCAL_SHA="$(git -C "$WORK" rev-parse HEAD)"
REMOTE_SHA="$(git -C "$WORK" ls-remote origin "refs/heads/$BRANCH" | cut -f1)"
[ "$LOCAL_SHA" = "$REMOTE_SHA" ] \
    || die "le distant ne pointe pas sur le commit publié ($REMOTE_SHA ≠ $LOCAL_SHA)"
info "→ renvoi publié : $(to_https "$REMOTE")/tree/$BRANCH/$SUBDIR (${LOCAL_SHA:0:7})"
info "→ depuis $SHA \"$SUBJECT\""

[ "$CLEAN" -eq 1 ] && rm -rf "$WORK"
exit 0
