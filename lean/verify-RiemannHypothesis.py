from pathlib import Path
import re
import subprocess

from lean_verifier import verify_lean_theorem


def normalize_signature(sig: str | None) -> str:
    """Normalise les espaces pour comparer deux sorties `#check @...` de façon robuste."""
    if not sig:
        return ""
    return re.sub(r"\s+", " ", sig.strip())


def build_and_verify(
    project_root: str = "/home/maths/rieman/lean",
    module_name: str = "RiemannHypothesis.RayleighRitz",
    theorem_name: str = "RayleighRitz.bound",
    source_file: str = "/home/maths/rieman/lean/RiemannHypothesis/RayleighRitz.lean",
    expected_signature: str | None = None,
) -> dict:
    root = Path(project_root)

    # 1. Compiler le module cible afin que son fichier `.olean` soit à jour
    build_proc = subprocess.run(
        ["lake", "build", module_name],
        cwd=root,
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )

    if build_proc.returncode != 0:
        return {
            "valid": False,
            "status": "INVALID",
            "reason": "Échec de `lake build` avant vérification.",
            "build_stderr": build_proc.stderr,
            "build_stdout": build_proc.stdout,
        }

    # 2. Exécuter la sonde Lean (`#check @` et `#print axioms`)
    report = verify_lean_theorem(
        project_root=project_root,
        module_name=module_name,
        theorem_name=theorem_name,
        source_file_for_scan=source_file,
        timeout_sec=180,
    )

    # 3. Vérifier la fidélité de la signature élaborée par `#check @`
    signature_ok = True
    if expected_signature is not None:
        observed_norm = normalize_signature(report.check_output)
        expected_norm = normalize_signature(expected_signature)
        signature_ok = observed_norm == expected_norm
        if not signature_ok:
            report.valid = False
            report.status = "INVALID"
            report.reasons.append(
                "La signature `#check @` ne correspond pas à l'énoncé attendu.\n"
                f"  Attendue  : {expected_signature}\n"
                f"  Observée  : {report.check_output}"
            )

    return {
        "valid": report.valid,
        "status": report.status,
        "signature_ok": signature_ok,
        "check_output": report.check_output,
        "declared_axioms": report.declared_axioms,
        "reasons": report.reasons,
        "llm_feedback": report.to_llm_feedback(),
    }


if __name__ == "__main__":
    # Théorème à vérifier : la borne de Rayleigh–Ritz (facteur 1), cœur d'`e_2b`.
    # `expected_signature=None` ⇒ on vérifie uniquement : compile + 0 `sorry` (pas de `sorryAx`).
    result = build_and_verify(
        project_root="/home/maths/rieman/lean",
        module_name="RiemannHypothesis.RayleighRitz",
        theorem_name="RayleighRitz.bound",
        source_file="/home/maths/rieman/lean/RiemannHypothesis/RayleighRitz.lean",
        expected_signature=None,
    )

    print("Statut :", result["status"], "| Valide :", result["valid"])
    print("Signature conforme :", result["signature_ok"])
    print("Signature #check @ :", result["check_output"])
    print("Axiomes :", result["declared_axioms"])
    if result["reasons"]:
        print("Motifs :", result["reasons"])
    print("\n--- Retour à envoyer au LLM ---")
    print(result["llm_feedback"])