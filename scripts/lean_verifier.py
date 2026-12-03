"""lean_verifier.py — vérificateur Lean 4 minimal et autonome.

Fournit `verify_lean_theorem` : sonde `#check @` (signature effective) et `#print axioms`
(clôture transitive des axiomes) d'un théorème, dans un module déjà compilé. Un théorème
est VALIDE ssi la sonde compile SANS erreur ET ne dépend PAS de `sorryAx` (preuve
complète, 0 `sorry`). La compilation elle-même (`lake build`) est laissée à l'appelant —
voir `verify_theorem.py`.
"""
from __future__ import annotations

import os
import re
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

#: Motif d'une erreur d'élaboration Lean 4 : `<fichier>:<ligne>:<colonne>: error: …`.
_LEAN_ERROR_RE = re.compile(r"(?m):\d+:\d+:\s*error\b")


@dataclass
class LeanReport:
    valid: bool = False
    status: str = "INVALID"
    check_output: str = ""
    declared_axioms: str = ""
    reasons: list[str] = field(default_factory=list)

    def to_llm_feedback(self) -> str:
        out = [f"Statut : {self.status} | Valide : {self.valid}"]
        if self.check_output:
            out.append(f"Signature (#check @) : {self.check_output}")
        if self.declared_axioms:
            out.append(f"Axiomes : {self.declared_axioms}")
        if self.reasons:
            out.append("Motifs : " + " | ".join(self.reasons))
        return "\n".join(out)


def _parse(output: str) -> tuple[str, str]:
    """Extrait (signature `#check @`, ligne d'axiomes `#print axioms`) du texte brut.

    La sonde émet d'abord la signature (`nom : type`, éventuellement précédée de `@`),
    puis la ligne `'nom' depends on axioms: [...]` — éventuellement continuée sur
    plusieurs lignes. On affecte donc les lignes au premier bloc rencontré, puis au
    second dès qu'une ligne commence par `'`.
    """
    signature_lines: list[str] = []
    axiom_lines: list[str] = []
    in_axioms = False
    for line in output.splitlines():
        if line.startswith("'"):
            in_axioms = True
        if in_axioms:
            axiom_lines.append(line.strip())
        else:
            signature_lines.append(line.strip())
    check_output = " ".join(" ".join(part.split()) for part in signature_lines).strip()
    axioms = " ".join(" ".join(part.split()) for part in axiom_lines).strip()
    return check_output, axioms


def verify_lean_theorem(
    project_root: str,
    module_name: str,
    theorem_name: str,
    source_file_for_scan: str,
    timeout_sec: int = 180,
) -> LeanReport:
    """Sonde `#check @theorem_name` + `#print axioms theorem_name` dans `module_name`.

    `source_file_for_scan` est conservé pour compatibilité d'API ; il n'est pas utilisé :
    la validité est décidée par la sonde Lean, pas par une analyse du fichier source.
    """
    root = Path(project_root)
    report = LeanReport()

    probe = f"import {module_name}\n#check @{theorem_name}\n#print axioms {theorem_name}\n"
    # Sonde dans un fichier temporaire UNIQUE : deux invocations concurrentes ne se
    # marchent pas dessus (un nom fixe `.verify_probe.lean` provoquait des mélanges).
    fd, probe_name = tempfile.mkstemp(prefix=".verify_probe_", suffix=".lean", dir=str(root))
    probe_file = Path(probe_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(probe)
        try:
            proc = subprocess.run(
                ["lake", "env", "lean", str(probe_file)],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=timeout_sec,
                check=False,
            )
        except subprocess.TimeoutExpired:
            report.reasons.append("timeout de la sonde Lean")
            return report
        except FileNotFoundError:
            report.reasons.append("la commande `lake` est introuvable")
            return report
    finally:
        probe_file.unlink(missing_ok=True)

    output = proc.stdout + "\n" + proc.stderr
    check_output, axioms = _parse(output)
    report.check_output = check_output
    report.declared_axioms = axioms

    # `lake env lean` renvoie un code ≠ 0 dès qu'une erreur d'élaboration est émise.
    # On n'utilise PAS `"error" in output` : des axiomes légitimes s'appellent
    # `e3_error_bound` ou `error_norm_eq_L2`, ce qui produisait un faux positif.
    has_error = proc.returncode != 0 or bool(_LEAN_ERROR_RE.search(output))
    has_sorry = "sorryAx" in axioms or "sorryAx" in output
    if has_error:
        report.reasons.append("la sonde Lean a échoué (erreur de compilation)")
    if has_sorry:
        report.reasons.append("le théorème dépend de `sorryAx` (preuve incomplète)")
    if not has_error and not has_sorry and not axioms:
        report.reasons.append("aucune ligne `#print axioms` dans la sortie")

    report.valid = (not has_error) and (not has_sorry)
    report.status = "VALID" if report.valid else "INVALID"
    return report
