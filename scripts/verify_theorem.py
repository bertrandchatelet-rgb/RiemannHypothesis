"""verify_theorem.py — vérifie un théorème Lean du dépôt (compile + `#print axioms`).

Le script compile un module du projet `lean/`, puis sonde le théorème avec
`#check @…` (signature effective) et `#print axioms` (clôture transitive des axiomes).
Un théorème est déclaré **VALIDE** ssi la sonde compile sans erreur **et** ne dépend
pas de `sorryAx` — c'est-à-dire si sa preuve est complète (aucun `sorry`).

Usage, depuis n'importe quel répertoire :

    python3 scripts/verify_theorem.py \\
        --module RiemannHypothesis.RHFinal \\
        --theorem riemannHypothesis_proved

Options :

    --module MODULE        module Lean à compiler (défaut : RiemannHypothesis.RHFinal)
    --theorem NAME         nom (séparé par des points) du théorème à sonder
                           (défaut : riemannHypothesis_proved)
    --project DIR          racine du projet Lean (défaut : <dépôt>/lean, résolu
                           relativement à ce fichier)
    --expect-signature S   si fourni, la signature `#check @` observée doit être
                           textuellement égale à S (espaces normalisés)
    --no-build             ne pas lancer `lake build` avant la sonde
    --timeout SEC          délai maximal de la sonde Lean (défaut : 180)

Code de sortie : 0 si VALIDE (et signature conforme lorsqu'elle est demandée), 1 sinon.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

# Permet `python3 scripts/verify_theorem.py` depuis n'importe quel répertoire :
# `lean_verifier` est cherché à côté de ce fichier.
sys.path.insert(0, str(Path(__file__).resolve().parent))

from lean_verifier import verify_lean_theorem  # noqa: E402

DEFAULT_MODULE = "RiemannHypothesis.RHFinal"
DEFAULT_THEOREM = "riemannHypothesis_proved"

#: Racine du dépôt = parent du répertoire `scripts/`.
REPO_ROOT = Path(__file__).resolve().parents[1]


def normalize_signature(sig: str | None) -> str:
    """Normalise les espaces pour comparer deux sorties `#check @...` de façon robuste."""
    if not sig:
        return ""
    return re.sub(r"\s+", " ", sig.strip())


def build_module(project: Path, module: str) -> tuple[bool, str]:
    """Compile `module` (assure que son `.olean` est à jour). Retourne (ok, message d'erreur)."""
    try:
        proc = subprocess.run(
            ["lake", "build", module],
            cwd=project,
            capture_output=True,
            text=True,
            timeout=3600,
            check=False,
        )
    except FileNotFoundError:
        return False, "la commande `lake` est introuvable (installez elan/lake puis relancez)."
    except subprocess.TimeoutExpired:
        return False, "`lake build` a dépassé le délai d'une heure."

    if proc.returncode != 0:
        return False, "`lake build` a échoué :\n" + (proc.stdout + proc.stderr)[-4000:]
    return True, ""


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Vérifie un théorème Lean (compilation + `#check @` + `#print axioms`).",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter,
    )
    parser.add_argument("--module", default=DEFAULT_MODULE, help="module Lean à compiler")
    parser.add_argument("--theorem", default=DEFAULT_THEOREM, help="théorème à sonder")
    parser.add_argument(
        "--project", default=str(REPO_ROOT / "lean"), help="racine du projet Lean"
    )
    parser.add_argument(
        "--expect-signature",
        default=None,
        help="signature `#check @` attendue (comparaison textuelle, espaces normalisés)",
    )
    parser.add_argument(
        "--no-build", action="store_true", help="sauter `lake build` (module déjà compilé)"
    )
    parser.add_argument("--timeout", type=int, default=180, help="délai maximal de la sonde")
    args = parser.parse_args(argv)

    project = Path(args.project).resolve()
    if not (project / "lakefile.lean").is_file():
        print(
            f"ERREUR : {project} n'est pas un projet Lean (`lakefile.lean` absent).",
            file=sys.stderr,
        )
        return 2

    if not args.no_build:
        print(f"-> lake build {args.module}  (dans {project}) ...", flush=True)
        ok, message = build_module(project, args.module)
        if not ok:
            print("ERREUR : " + message, file=sys.stderr)
            return 1

    # Sonde `#check @` + `#print axioms` (fichier temporaire créé puis supprimé).
    report = verify_lean_theorem(
        project_root=str(project),
        module_name=args.module,
        theorem_name=args.theorem,
        source_file_for_scan="",
        timeout_sec=args.timeout,
    )

    signature_ok = True
    if args.expect_signature is not None:
        signature_ok = normalize_signature(report.check_output) == normalize_signature(
            args.expect_signature
        )
        if not signature_ok:
            report.valid = False
            report.status = "INVALID"
            report.reasons.append(
                "la signature `#check @` ne correspond pas à l'énoncé attendu.\n"
                f"  Attendue : {args.expect_signature}\n"
                f"  Observée : {report.check_output}"
            )

    print(f"Module             : {args.module}")
    print(f"Theoreme           : {args.theorem}")
    print(f"Statut             : {report.status} | valide : {report.valid}")
    if args.expect_signature is not None:
        print(f"Signature conforme : {signature_ok}")
    if report.check_output:
        print(f"Signature          : {report.check_output}")
    if report.declared_axioms:
        print(f"Axiomes            : {report.declared_axioms}")
    for reason in report.reasons:
        print(f"Motif              : {reason}")

    if report.valid:
        print("\nRESULTAT: VALIDE (preuve complete : aucune dependance a `sorryAx`)")
        return 0
    print("\nRESULTAT: INVALIDE (voir les motifs ci-dessus)")
    return 1


if __name__ == "__main__":
    sys.exit(main())
