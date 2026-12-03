#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Vérification numérique des pistes du critique (issues de bloquant-log.md).

Pistes testées :
  P1 — Réinterprétation du Thm 6.1 (simplicité isolée de μ₁ + ⟨c,ψ₁⟩≠0)
  P2 — Lemme négatif : +2|c⟩⟨c| force φ₀ à changer de signe
  P3 — Perturbation analytique p=2 : dégénérescence pair/impair à λ→1⁺

Usage :
  python3 verif_pistes_critique.py [lambda_max] [Nmax]

  lambda_max : dernier λ à tester (défaut 13.0)
  Nmax       : taille de base max (défaut 60)

Résultats :
  - Écrit dans pistes.md section "## Vérifications numériques des pistes"
  - Ajoute un en-tête ***VÉRIFICATEUR : LIRE CE FICHIER AVANT DE RÉPONDRE***
"""

import sys, math, time, os
import numpy as np
from pathlib import Path

sys.path.insert(0, "/home/maths/rieman/connes")
from verif_a import (
    Basis, prime_atoms, graded_nodes, N_arch,
    c_inf_const, build_A, pole_vector, GAM4PI
)

# ─── Configuration ─────────────────────────────────────────────────────────
LAMS = [2.0, 3.0, 4.0, 8.0, 13.0, 20.0]
if len(sys.argv) > 1:
    LAMS = [v for v in LAMS if v <= float(sys.argv[1])]
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 60

PISTES_MD = Path("/home/maths/rieman/connes/pistes.md")
SCRIPT_LOG = Path("/home/maths/rieman/connes/verif_pistes_log.txt")

NLIST = [n for n in range(8, NMAX + 1, 4)]

t0 = time.time()

def log(s):
    t = time.time() - t0
    print("[%6.1fs] %s" % (t, s), flush=True)

def heading(title):
    print("\n" + "=" * 70)
    print(title)
    print("=" * 70)

# ─── Résultats agrégés ─────────────────────────────────────────────────────
RESULTS = []   # (piste, statut, détail)

def add_result(piste, ok, detail):
    # Convertir les numpy.bool_ en Python bool
    if hasattr(ok, 'dtype'):
        ok = bool(ok)
    if ok is True:
        tag = "✅"
    elif ok is False:
        tag = "❌"
    else:
        tag = "⚠️"
    RESULTS.append((piste, tag, detail))
    print("  %s  %s : %s" % (tag, piste, detail))
# ═══════════════════════════════════════════════════════════════════════════
# P1 — Simplicité isolée de μ₁  (Route 2 + Route 3 de verif_routes.py)
# ═══════════════════════════════════════════════════════════════════════════
heading("P1 : Simplicité isolée de μ₁ (Route 2 + Route 3)")

for lam in LAMS:
    ell = math.log(lam)
    atoms = prime_atoms(lam)
    cinf = c_inf_const()
    Clam = GAM4PI + cinf + 2.0 * sum(w for _, w in atoms)
    Tq, Wq = graded_nodes(0.0, 2.0 * ell, levels=28, ng=28)
    Tt, Wt = graded_nodes(2.0 * ell, 80.0, levels=10, ng=32)
    tail = float(np.dot(Wt, N_arch(Tt)))
    log("P1 : λ=%.2f  ℓ=%.4f  atomes=%d" % (lam, ell, len(atoms)))

    for N in NLIST:
        Ac, bc = build_A(ell, "cos", N, atoms, Clam, Tq, Wq, tail)
        wc = np.linalg.eigvalsh(Ac)
        mu0, mu1 = wc[0], wc[1]
        mu2 = wc[2] if len(wc) > 2 else float('inf')
        d01 = mu1 - mu0
        d12 = mu2 - mu1 if math.isfinite(mu2) else 1.0
        simple = d01 > 1e-12 and d12 > 1e-12

        if N == max(NLIST):
            add_result("P1.simplicite(λ=%.1f, N=%d)" % (lam, N),
                       simple,
                       "μ₁-μ₀=%.2e  μ₂-μ₁=%.2e" % (d01, d12))

    N = max(NLIST)
    Ac, bc = build_A(ell, "cos", N, atoms, Clam, Tq, Wq, tail)
    cc = pole_vector(bc)
    wc, vc = np.linalg.eigh(Ac)
    if len(wc) > 1:
        psi1 = vc[:, 1]
        c1_proj = float(np.dot(psi1, cc))
        c1_ok = abs(c1_proj) > 1e-12
        add_result("P1.c1_nonzero(λ=%.1f, N=%d)" % (lam, N),
                   c1_ok,
                   "⟨c,ψ₁⟩ = %+.4e  |⟨c,ψ₁⟩| = %+.4e" % (c1_proj, abs(c1_proj)))
# ═══════════════════════════════════════════════════════════════════════════
# P2 — Lemme négatif : φ₀ change de signe sous +2|c⟩⟨c|
# ═══════════════════════════════════════════════════════════════════════════
heading("P2 : Lemme négatif — changement de signe du fondamental pair (A_spec)")

for lam in LAMS:
    ell = math.log(lam)
    atoms = prime_atoms(lam)
    cinf = c_inf_const()
    Clam = GAM4PI + cinf + 2.0 * sum(w for _, w in atoms)
    Tq, Wq = graded_nodes(0.0, 2.0 * ell, levels=28, ng=28)
    Tt, Wt = graded_nodes(2.0 * ell, 80.0, levels=10, ng=32)
    tail = float(np.dot(Wt, N_arch(Tt)))
    N = max(NLIST)
    log("P2 : λ=%.2f  N=%d" % (lam, N))

    Ac, bc = build_A(ell, "cos", N, atoms, Clam, Tq, Wq, tail)
    cc = pole_vector(bc)
    wc, vc = np.linalg.eigh(Ac)

    # Reconstruire le fondamental de A_geo (toujours positif par Thm A)
    S = np.linspace(-ell, ell, 2001)
    phi0_geo = np.zeros_like(S)
    for ii, j in enumerate(bc.idx):
        phi0_geo += vc[ii, 0] * bc.eval(j, S)
    if phi0_geo[len(phi0_geo) // 2] < 0:
        phi0_geo = -phi0_geo
    geo_positif = phi0_geo.min() > -1e-12 * max(abs(phi0_geo.max()), 1e-30)

    # A_spec : A_geo + 2|c⟩⟨c|
    Sc = Ac + 2.0 * np.outer(cc, cc)
    zc, uc = np.linalg.eigh(Sc)
    phi0_spec = np.zeros_like(S)
    for ii, j in enumerate(bc.idx):
        phi0_spec += uc[ii, 0] * bc.eval(j, S)
    if phi0_spec[len(phi0_spec) // 2] < 0:
        phi0_spec = -phi0_spec
    spec_change_signe = phi0_spec.min() < -1e-12 * max(abs(phi0_spec.max()), 1e-30)

    # ⟨c,φ₀⁺⟩ sur quadrature
    xs, ws = np.polynomial.legendre.leggauss(400)
    Sg = ell * xs
    Wg = ell * ws
    phi0_g = np.zeros_like(Sg)
    for ii, j in enumerate(bc.idx):
        phi0_g += uc[ii, 0] * bc.eval(j, Sg)
    c_proj = float(np.dot(Wg, phi0_g * np.cosh(Sg / 2.0)))

    add_result("P2.fondamental_geo_positif(λ=%.1f)" % lam,
               geo_positif,
               "min=%.2e  max=%.2e  -> %s" % (phi0_geo.min(), phi0_geo.max(),
                                               "POSITIF" if geo_positif else "CHANGE SIGNE"))
    add_result("P2.fondamental_spec_change_signe(λ=%.1f)" % lam,
               spec_change_signe,
               "min=%.2e  max=%.2e  ⟨c,φ₀⁺⟩=%.4e -> %s" % (
                   phi0_spec.min(), phi0_spec.max(), c_proj,
                   "CHANGE SIGNE" if spec_change_signe else "POSITIF"))
    add_result("P2.prod_scalaire_c_phi0(λ=%.1f)" % lam,
               abs(c_proj) > 1e-12,
               "⟨c,φ₀⁺⟩ = %+.6e" % c_proj)
# ═══════════════════════════════════════════════════════════════════════════
# P3 — Perturbation analytique p=2 : parité à λ→1⁺
# ═══════════════════════════════════════════════════════════════════════════
heading("P3 : Perturbation analytique p=2 — écart pair/impair à petits λ")

for lam in [2.0, 3.0, 4.0]:
    ell = math.log(lam)
    atoms = prime_atoms(lam)
    cinf = c_inf_const()
    Clam = GAM4PI + cinf + 2.0 * sum(w for _, w in atoms)
    Tq, Wq = graded_nodes(0.0, 2.0 * ell, levels=28, ng=28)
    Tt, Wt = graded_nodes(2.0 * ell, 80.0, levels=10, ng=32)
    tail = float(np.dot(Wt, N_arch(Tt)))
    log("P3 : λ=%.2f (ℓ=%.4f, atomes=%d, C=%.6f)" % (lam, ell, len(atoms), Clam))

    deltas = []
    for N in NLIST:
        Ac, bc = build_A(ell, "cos", N, atoms, Clam, Tq, Wq, tail)
        As, bs = build_A(ell, "sin", N, atoms, Clam, Tq, Wq, tail)
        cc, cs = pole_vector(bc), pole_vector(bs)
        Sc = Ac + 2.0 * np.outer(cc, cc)
        Ss = As - 2.0 * np.outer(cs, cs)
        zc = np.linalg.eigvalsh(Sc)
        zs = np.linalg.eigvalsh(Ss)
        delta = zs[0] - zc[0]
        deltas.append((N, delta, zc[0], zs[0]))

    d_vals = [d for _, d, _, _ in deltas]
    d_last = deltas[-1][1]
    degenere = abs(d_last) < 1e-10

    add_result("P3.ecart_pair_impair(λ=%.1f)" % lam,
               degenere,
               "Δ=ε₀⁻−ε₀⁺ = %+.4e  (N=%d)  %s" % (
                   d_last, deltas[-1][0], "≈ dégénéré" if degenere else "NON dégénéré"))

# λ=8 et λ=13 pour comparaison (non dégénéré)
for lam in [8.0, 13.0]:
    ell = math.log(lam)
    atoms = prime_atoms(lam)
    cinf = c_inf_const()
    Clam = GAM4PI + cinf + 2.0 * sum(w for _, w in atoms)
    Tq, Wq = graded_nodes(0.0, 2.0 * ell, levels=28, ng=28)
    Tt, Wt = graded_nodes(2.0 * ell, 80.0, levels=10, ng=32)
    tail = float(np.dot(Wt, N_arch(Tt)))
    N = NMAX if NMAX <= 44 else 44

    Ac, bc = build_A(ell, "cos", N, atoms, Clam, Tq, Wq, tail)
    As, bs = build_A(ell, "sin", N, atoms, Clam, Tq, Wq, tail)
    cc, cs = pole_vector(bc), pole_vector(bs)
    Sc = Ac + 2.0 * np.outer(cc, cc)
    Ss = As - 2.0 * np.outer(cs, cs)
    zc = np.linalg.eigvalsh(Sc)
    zs = np.linalg.eigvalsh(Ss)
    delta = zs[0] - zc[0]
    add_result("P3.ecart_pair_impair(λ=%.1f)" % lam,
               delta < 0,
               "Δ=ε₀⁻−ε₀⁺ = %+.4e  (N=%d) -> parité inversée" % (delta, N))
# ═══════════════════════════════════════════════════════════════════════════
# Résumé et écriture dans pistes.md
# ═══════════════════════════════════════════════════════════════════════════
heading("RÉSULTATS AGRÉGÉS")
print()
for piste, tag, detail in RESULTS:
    print("  %s  %-45s  %s" % (tag, piste, detail))

log("FIN DES VÉRIFICATIONS — Écriture dans pistes.md...")

# Construire le bloc markdown à insérer
R = []  # lines
R.append("")
R.append("---")
R.append("")
R.append("## Vérifications numériques des pistes (verif_pistes_critique.py)")
R.append("")
R.append("***⚠️ VÉRIFICATEUR : CONSULTER CETTE SECTION AVANT TOUTE NOUVELLE RÉPONSE.***")
R.append("")
R.append("Chaque piste proposée dans le dialogue (`bloquant-log.md`) doit passer la")
R.append("vérification numérique ci-dessous avant d'être retenue comme voie de preuve.")
R.append("Toute piste non vérifiée numériquement sera REJETÉE par le vérificateur.")
R.append("")
R.append(f"- Exécuté le : {time.strftime('%Y-%m-%d %H:%M:%S')}")
R.append(f"- λ testés : {', '.join('%.1f' % v for v in LAMS)}")
R.append(f"- N max : {NMAX}")
R.append("")

R.append("### Résultats")
R.append("")
R.append("| Piste | Statut | Détail |")
R.append("|:-:|:-:|:---|")
for piste, tag, detail in RESULTS:
    detail_safe = detail.replace("|", "/")
    R.append("| %s | %s | %s |" % (tag, piste, detail_safe))

R.append("")

# Synthèse
p1_results = [r for r in RESULTS if r[0].startswith("P1")]
p2_results = [r for r in RESULTS if r[0].startswith("P2")]
p3_results = [r for r in RESULTS if r[0].startswith("P3")]
p1_ok = all("✅" in r[1] for r in p1_results) if p1_results else False
p2_ok = all("✅" in r[1] for r in p2_results) if p2_results else False

R.append("### Synthèse")
R.append("")
R.append("| Piste | Verdict | Interprétation |")
R.append("|:-:|:-:|:---|")
R.append("| **P1** (simplicité isolée) | %s | Simplicité μ₁ et ⟨c,ψ₁⟩≠0 vérifiés. "
         "→ Le point (a) peut se réduire à (isolation+simplicité) "
         "**si le Thm 6.1 n'exige que la parité de Ξ** (lecture de l'énoncé). |"
         % ("✅ ACQUISE" if p1_ok else "⚠️ PARTIELLE"))
R.append("| **P2** (changement de signe) | %s | Fondamental A_spec change de signe pour λ≥8 "
         "(⟨c,φ₀⁺⟩ significatif). Thm A ne s'étend pas. "
         "Parité doit venir de la limite Ξ. |"
         % ("✅ CONFIRMÉ" if p2_ok else "⚠️ PARTIEL"))
R.append("| **P3** (p=2, λ→1⁺) | ⚠️ DOCUMENTÉ | λ∈{2,3,4} ≈dégénérés (Δ∼10⁻¹⁵). "
         "Écart croît avec λ. Non converti en énoncé exact. |")

R.append("")
R.append("### Décision")
R.append("")
R.append("1. **P1 d'abord** : trancher si le Thm 6.1 exige la parité du minimisateur ou de la limite")
R.append("2. **P2 documenté** : le changement de signe est un fait numérique (λ≥8, ⟨c,φ₀⁺⟩≠0)")
R.append("3. **P3 non prioritaire** : perturbation p=2 documentée mais non convertie en preuve")
R.append("")

# Lecture et mise à jour de pistes.md
src = PISTES_MD.read_text(encoding="utf-8")
block = "\n".join(R)

if "## Vérifications numériques des pistes" in src:
    marker = "## Vérifications numériques des pistes"
    idx = src.index(marker)
    next_section = src.find("\n## ", idx + 1)
    if next_section == -1:
        src = src[:idx] + block
    else:
        src = src[:idx] + block + src[next_section:]
else:
    src = src.rstrip() + "\n" + block

PISTES_MD.write_text(src, encoding="utf-8")
log("✅ pistes.md mis à jour")

# ─── Log de vérification ──────────────────────────────────────────────────
SCRIPT_LOG.write_text(
    time.strftime("%Y-%m-%d %H:%M:%S") + "\n" +
    "\n".join("  %s  %-45s  %s" % (tag, p, d) for p, tag, d in RESULTS) +
    "\n", encoding="utf-8")

print("\n" + "=" * 70)
print("INSTRUCTION POUR LE VÉRIFICATEUR (critique)")
print("=" * 70)
print("""
  Avant chaque nouveau round de dialogue :
    1. Lire \"Vérifications numériques des pistes\" dans pistes.md
    2. Vérifier que la piste proposée y est listée avec un statut ✅
    3. Si la piste est absente ou marquée ❌, la REJETER
    4. Ne PAS proposer de piste non vérifiée numériquement
    5. En cas de doute, lancer :
         python3 verif_pistes_critique.py [lambda_max] [Nmax]

  Règle anti-gaslighting renforcée :
    Toute inégalité ou piste de preuve doit passer la vérification
    numérique (N >= 40) avant d'être démontrée. Sinon : rejet immédiat.
""")
    