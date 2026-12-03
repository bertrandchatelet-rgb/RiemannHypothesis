"""lean_verifier.py — vérificateur Lean 4 minimal et autonome.

Fournit `verify_lean_theorem` : compile le module, puis sonde `#check @` (signature) et
`#print axioms` (dépendance axiomatique) du théorème. Un théorème est VALIDE ssi la sonde
compile SANS erreur ET ne dépend PAS de `sorryAx` (preuve complète, 0 `sorry`).
"""
from __future__ import annotations

import subprocess
from dataclasses import dataclass, field
from pathlib import Path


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
    """Extrait (signature `#check @`, ligne d'axiomes `#print axioms`) du texte brut."""
    check_output = ""
    axioms = ""
    lines = output.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("@"):
            # signature : concaténer jusqu'à la ligne d'axiomes (commence par "'") ou fin
            check_output = line
            j = i + 1
            while j < len(lines) and not lines[j].startswith("'"):
                check_output += " " + lines[j].strip()
                j += 1
            i = j
            continue
        if line.startswith("'"):
            axioms = line
        i += 1
    return check_output, axioms


def verify_lean_theorem(
    project_root: str,
    module_name: str,
    theorem_name: str,
    source_file_for_scan: str,
    timeout_sec: int = 180,
) -> LeanReport:
    root = Path(project_root)
    report = LeanReport()

    probe = f"import {module_name}\n#check @{theorem_name}\n#print axioms {theorem_name}\n"
    probe_file = root / ".verify_probe.lean"
    probe_file.write_text(probe)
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
        probe_file.unlink(missing_ok=True)
        return report
    probe_file.unlink(missing_ok=True)

    output = proc.stdout + "\n" + proc.stderr
    check_output, axioms = _parse(output)
    report.check_output = check_output
    report.declared_axioms = axioms

    has_error = "error" in output
    has_sorry = "sorryAx" in output
    if has_error:
        report.reasons.append("la sonde Lean a échoué (erreur de compilation)")
    if has_sorry:
        report.reasons.append("le théorème dépend de `sorryAx` (preuve incomplète)")

    report.valid = (not has_error) and (not has_sorry)
    report.status = "VALID" if report.valid else "INVALID"
    return report
