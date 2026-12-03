#!/usr/bin/env bash
# publish.sh — publie cette révision aux deux endroits où les matériaux doivent être :
#
#   1. le dépôt dédié `bertrandchatelet-rgb/RiemannHypothesis` — maison principale, où le
#      projet occupe la racine (un lecteur intéressé par la conjecture ne télécharge que lui :
#      ~5 Mo au lieu des ~68 Mo de `ia` avec ses trois autres sous-projets) ;
#   2. le sous-dossier `RiemanHypothesis/` du dépôt `bertrandchatelet-rgb/ia` — l'URL citée
#      verbatim par l'annexe D de l'article, donc conservée comme miroir.
#
# Pourquoi un script pour (2) : ce dépôt de travail a son propre historique, sans rapport avec
# celui de `ia`. Pousser `main` tel quel écraserait (ou serait rejeté par) `ia`. On exporte
# donc exactement les fichiers *suivis* — `git archive HEAD`, aucun artefact de build — dans
# le sous-dossier cible d'un clone de travail jetable, on y commite, et on pousse ce commit.
# (1) est un simple `git push` de l'historique local : rien à exporter, le contenu est
# identique par construction, et le script vérifie ensuite que les deux arbres coïncident.
#
# Usage :
#   scripts/publish.sh                  # publie aux deux endroits
#   scripts/publish.sh -n               # simulation : commit local + deux `push --dry-run`
#   scripts/publish.sh -m "message"     # message de commit du miroir personnalisé
#   scripts/publish.sh -r URL -b BR -d DIR
#
# Options :
#   -p URL   dépôt projet        (défaut : git@github.com:bertrandchatelet-rgb/RiemannHypothesis.git ;
#                                 `-p none` pour ne publier que le miroir)
#   -r URL   dépôt miroir        (défaut : git@github.com:bertrandchatelet-rgb/ia.git)
#   -b BR    branche distante    (défaut : main ; vaut pour les deux dépôts)
#   -s SUB   sous-dossier miroir (défaut : RiemanHypothesis)
#   -d DIR   clone de travail    (défaut : ${TMPDIR:-/tmp}/rieman-publish)
#   -m MSG   message de commit   (défaut : dérivé du HEAD local)
#   -n       simulation          (aucun octet n'est envoyé aux distants)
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

# Vérifie que le miroir et le dépôt projet portent exactement le même arbre. C'est
# l'invariant de l'architecture : deux URL, un seul contenu.
assert_same_tree() {
    local ref="$1" mirror_tree project_tree
    mirror_tree="$(git -C "$WORK" rev-parse "${ref}:${SUBDIR}")" \
        || die "arbre du miroir illisible (${ref}:${SUBDIR})"
    project_tree="$(git -C "$ROOT" rev-parse 'HEAD^{tree}')" \
        || die "arbre local illisible"
    [ "$mirror_tree" = "$project_tree" ] \
        || die "divergence : miroir ${mirror_tree} ≠ projet ${project_tree}"
    info "→ cohérence : arbre identique dans les deux dépôts (${mirror_tree:0:12})"
}

usage() { awk 'NR>1 && /^#/ {sub(/^# ?/, ""); print; next} NR>1 {exit}' "$0"; exit 0; }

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

command -v git >/dev/null || die "git est introuvable"
command -v tar >/dev/null || die "tar est introuvable"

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
[ -n "$MESSAGE" ] || MESSAGE="RiemanHypothesis: sync from working copy ($SHA)"

# Identité du commit publié : celle du commit local exporté. On ne dépend donc pas d'une
# `user.email` globale, souvent absente sur une machine de calcul.
AUTHOR_NAME="$(git -C "$ROOT" log -1 --format=%an)"
AUTHOR_EMAIL="$(git -C "$ROOT" log -1 --format=%ae)"
[ -n "$AUTHOR_NAME" ] && [ -n "$AUTHOR_EMAIL" ] \
    || die "le commit $SHA n'a pas d'auteur identifiable"

# --- 1. dépôt projet : poussée directe de l'historique local ----------------
# Le projet occupe la racine de ce dépôt : un lecteur qui ne s'intéresse qu'à la conjecture
# n'a que ces ~4 Mo à télécharger. Rien à exporter, le contenu est identique par construction.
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

# --- 2. miroir `ia/<SUBDIR>` ------------------------------------------------
# --- clone de travail -------------------------------------------------------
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

TARGET="$WORK/$SUBDIR"

# --- export des fichiers suivis (aucun artefact de build) -------------------
rm -rf "$TARGET"
mkdir -p "$TARGET"
git -C "$ROOT" archive --format=tar HEAD | tar -x -C "$TARGET" \
    || die "export de l'arbre local impossible"

if find "$TARGET" \( -name .lake -o -name __pycache__ -o -name '*.olean' \) -print -quit \
        | grep -q .; then
    die "artefact de build présent dans l'export ($TARGET) : vérifier .gitignore"
fi

FILES="$(find "$TARGET" -type f | wc -l | tr -d ' ')"
SIZE="$(du -sh "$TARGET" | cut -f1)"
info "→ $FILES fichiers exportés ($SIZE) depuis $SHA \"$SUBJECT\""

# --- commit dans le clone de travail ---------------------------------------
git -C "$WORK" add -A -- "$SUBDIR"

# Certains systèmes de fichiers (NTFS/drvfs, tmpfs exotiques) ignorent le bit exécutable :
# `git add` y enregistrerait 100644 pour tout. On rétablit donc, depuis l'index local, le
# mode exact de chaque fichier exécutable.
git -C "$ROOT" ls-tree -r HEAD \
    | awk -F'\t' '$1 ~ /^100755 / {print $2}' \
    | while IFS= read -r path; do
          git -C "$WORK" update-index --chmod=+x -- "$SUBDIR/$path"
      done

if git -C "$WORK" diff --cached --quiet; then
    info "rien à publier dans le miroir : $SUBDIR est déjà à jour avec $SHA"
    [ "$PROJECT" = "none" ] || assert_same_tree "origin/$BRANCH"
    [ "$CLEAN" -eq 1 ] && rm -rf "$WORK"
    exit 0
fi
info "→ différences à publier :"
git -C "$WORK" diff --cached --stat | tail -n 6
git -C "$WORK" -c user.name="$AUTHOR_NAME" -c user.email="$AUTHOR_EMAIL" \
    commit --quiet -m "$MESSAGE"
info "→ commit : $(git -C "$WORK" log -1 --format='%h %an <%ae> — %s')"

# --- push ------------------------------------------------------------------
if [ "$DRY_RUN" -eq 1 ]; then
    git -C "$WORK" push --dry-run origin "HEAD:$BRANCH"
    info "simulation terminée : rien n'a été poussé"
    exit 0
fi
git -C "$WORK" push origin "HEAD:$BRANCH"

# --- vérification du distant -----------------------------------------------
LOCAL_SHA="$(git -C "$WORK" rev-parse HEAD)"
REMOTE_SHA="$(git -C "$WORK" ls-remote origin "refs/heads/$BRANCH" | cut -f1)"
[ "$LOCAL_SHA" = "$REMOTE_SHA" ] \
    || die "le distant ne pointe pas sur le commit publié ($REMOTE_SHA ≠ $LOCAL_SHA)"
info "publié : $REMOTE ($BRANCH) → ${LOCAL_SHA:0:7}"
info "URL    : $(printf '%s' "$REMOTE" \
    | sed -E 's#^git@([^:]+):(.*)\.git$#https://\1/\2#; s#\.git$##')/tree/$BRANCH/$SUBDIR"
[ "$PROJECT" = "none" ] || assert_same_tree HEAD
[ "$CLEAN" -eq 1 ] && rm -rf "$WORK"
exit 0
