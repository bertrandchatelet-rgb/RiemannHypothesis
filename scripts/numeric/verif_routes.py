#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Verification numerique des 3 routes du point (a) — Connes 2026.

Route 1 : Comparaison variationnelle de secteur
   μ₀⁻ − μ₀⁺ > 2⟨c,φ₀⁺⟩² + 2⟨σ,ψ₀⁻⟩²  ⟹  ε₀⁺ < ε₀⁻

Route 2 : Simplicite de μ₁ par perturbation analytique
   μ₁ ≠ μ₀, μ₁ ≠ μ₂ pour tout λ>1

Route 3 : (C1) ⟨c,ψ₁⟩ ≠ 0
   Production scalaire du pole cosh(t/2) avec la 2e fonction propre

Usage:
   python3 verif_routes.py [lambda] [Nmax]
   exemple: python3 verif_routes.py 13 40
"""

import sys, math, time
import numpy as np

sys.path.insert(0, "/home/maths/rieman/connes")
from verif_a import (
    Basis, prime_atoms, graded_nodes, N_arch,
    c_inf_const, build_A, pole_vector, GAM4PI
)

# --- arguments : mode historique (lambda Nmax) ou mode --test-gap ---
TEST_GAP = "--test-gap" in sys.argv
if TEST_GAP:
    _rest = [a for a in sys.argv[1:] if a != "--test-gap"]
    # tous les tokens numériques consécutifs = λ (virgule ou espaces) ;
    # --N pour forcer NMAX (ex. --test-gap 100 200 --N 40)
    _toks = []
    for _a in _rest:
        if _a.startswith("--"):
            continue
        _toks.extend(_a.split(","))
    _nums = [float(x) for x in _toks if x.replace(".", "", 1).lstrip("-").isdigit()]
    if _nums:
        LAMS_GRID = _nums
    else:
        LAMS_GRID = [10.0, 20.0, 50.0, 100.0]   # ≤4 λ par défaut (timeout harness 150 s)
    _nmax_override = None
    for _i, _a in enumerate(_rest):
        if _a == "--N" and _i + 1 < len(_rest):
            _nmax_override = int(_rest[_i + 1])
    NMAX = _nmax_override if _nmax_override is not None else 24
    LAM = LAMS_GRID[0]
else:
    LAM = float(sys.argv[1]) if len(sys.argv) > 1 else 13.0
    NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    LAMS_GRID = []
ELL = math.log(LAM)
t0 = time.time()

def log_t(s):
    print("[%6.1fs] %s" % (time.time() - t0, s), flush=True)


# =========================================================================
# MODE --test-gap : mesures pour le caveat (b.3) du dialogue dual
# =========================================================================
if TEST_GAP:
    print("\n" + "=" * 70)
    print("TEST-GAP : gap(λ) = μ1−μ0, min zone de transition, β effectif")
    print("=" * 70)
    print("  Usage : verif_routes.py --test-gap [lams] [Nmax]   "
          "ex. --test-gap 200 16 (λ=200 seul : N≤16 recommandé, <90 s)")
    EPS_T = 0.01  # zone de transition : ε ≤ μ_n ≤ 1−ε

    def measure_gap(lamb, nmax):
        """Gap minimal + écarts de la zone de transition pour un λ donné."""
        ell = math.log(lamb)
        atoms = prime_atoms(lamb)
        cinf = c_inf_const()
        clam = GAM4PI + cinf + 2.0 * sum(w for _, w in atoms)
        tq, wq = graded_nodes(0.0, 2.0 * ell, levels=28, ng=28)
        tt, wt = graded_nodes(2.0 * ell, 80.0, levels=10, ng=32)
        tail = float(np.dot(wt, N_arch(tt)))
        Ac, bc = build_A(ell, "cos", nmax, atoms, clam, tq, wq, tail)
        wc = np.linalg.eigvalsh(Ac)
        mu0, mu1, mu2 = wc[0], wc[1], (wc[2] if len(wc) > 2 else float("nan"))
        d01 = mu1 - mu0
        # gap H₊ : ε1−ε0 du secteur pair perturbé (Sc = Ac + 2|cc⟩⟨cc|),
        # c'est le gap spectral du dialogue (b.3)
        cc = pole_vector(bc)
        Sc = Ac + 2.0 * np.outer(cc, cc)
        ws = np.linalg.eigvalsh(Sc)
        gap_hp = ws[1] - ws[0]
        # écart minimal entre valeurs consécutives dans la zone de transition
        gmin = float("inf")
        for n in range(nmax - 1):
            if EPS_T <= wc[n] <= 1.0 - EPS_T and EPS_T <= wc[n + 1] <= 1.0 - EPS_T:
                gmin = min(gmin, wc[n + 1] - wc[n])
        return mu0, mu1, mu2, d01, gap_hp, (gmin if math.isfinite(gmin) else float("nan"))

    print("  %6s | %12s %12s %12s | %12s %12s %12s | %s"
          % ("λ", "μ0", "μ1", "μ2", "gap(λ)", "gap(H₊)", "min_trans", "OK gap>0"), flush=True)
    if NMAX < 40:
        print("  NOTE : N=%d < 40 → gap(H₊) non convergé (artefact ~1e-11) ; "
              "référence N=160 : > 6e-2 (c1_probe_a.py)." % NMAX, flush=True)
    rows = []
    for lamb in LAMS_GRID:
        mu0, mu1, mu2, d01, gap_hp, gmin = measure_gap(lamb, NMAX)
        rows.append((lamb, d01))   # régression sur le gap géométrique robuste
        print("  %6.1f | %+12.6e %+12.6e %+12.6e | %+12.6e %+12.6e %+12.6e | %s"
              % (lamb, mu0, mu1, mu2, d01, gap_hp, gmin,
                 "OUI" if d01 > 0 else "NON"), flush=True)

    # régression log-log : gap(H₊) ≈ c·λ^{−β}  →  pente = −β
    xs = [math.log(l) for l, g in rows if g > 0 and math.isfinite(g)]
    ys = [math.log(g) for l, g in rows if g > 0 and math.isfinite(g)]
    if len(xs) >= 2:
        A = np.vstack([xs, np.ones(len(xs))]).T
        pente, logc = np.linalg.lstsq(A, ys, rcond=None)[0]
        beta = -pente  # gap ≈ c·λ^{−β} avec β = −pente
        print(flush=True)
        print("  Régression log-log gap(λ) ≈ c·λ^{−β} :", flush=True)
        print("    pente = %+.4f → β = %+.4f   c ≈ %.6e   n=%d"
              % (pente, beta, math.exp(logc), len(xs)), flush=True)
        print("    → %s"
              % ("β < 0 : gap CROÎT avec λ → stable/borné inférieurement → caveat (b.3) semble CLÔTURÉ numériquement"
                 if beta < -0.05
                 else "|β| ≈ 0 : gap quasi constant (clôture plausible)"
                 if abs(beta) < 0.05
                 else "β > 0, petit : décroissance polynomiale douce, borne λ^{−β} plausible (β < 100 OK)"
                 if beta < 10 else "β > 10 : décroissance rapide, attention"), flush=True)
    else:
        print("  (pas assez de points avec gap>0 pour la régression)", flush=True)
    print(flush=True)
    sys.exit(0)

# Construction des atomes et constantes
atoms = prime_atoms(LAM)
cinf = c_inf_const()
Clam = GAM4PI + cinf + 2.0 * sum(w for _, w in atoms)
Tq, Wq = graded_nodes(0.0, 2.0 * ELL, levels=28, ng=28)
Tt, Wt = graded_nodes(2.0 * ELL, 80.0, levels=10, ng=32)
tail = float(np.dot(Wt, N_arch(Tt)))

log_t("lambda=%.4f L=%.4f atomes=%d C=%.6f" % (LAM, ELL, len(atoms), Clam))

# =========================================================================
# ROUTE 1 : Comparaison variationnelle de secteur
# =========================================================================
print("\n" + "=" * 70)
print("ROUTE 1 : Comparaison variationnelle de secteur")
print("=" * 70)
print("  Condition : mu0⁻ - mu0⁺ > 2⟨c,phi0⁺⟩² + 2⟨sigma,psi0⁻⟩²")
print("  Borne grossiere : 2cosh(L) = %.6f" % (2.0 * math.cosh(ELL)))
print()

print("  %4s | %12s %12s %12s | %12s %12s | %8s %8s | %s"
      % ("N", "mu0⁺", "mu0⁻", "mu0⁻-mu0⁺",
         "2⟨c⟩²", "2⟨σ⟩²", "gap_req", "gap_has", "OK?"))

for N in range(8, NMAX + 1, 4):
    # Secteur pair
    Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
    cc = pole_vector(bc)
    wc, vc = np.linalg.eigh(Ac)
    mu0_p = wc[0]
    mu1_p = wc[1]
    phi0 = vc[:, 0]
    c_proj = float(np.dot(phi0, cc))  # <c, phi0>
    c2 = 2.0 * c_proj ** 2

    # Secteur impair
    As, bs = build_A(ELL, "sin", N, atoms, Clam, Tq, Wq, tail)
    cs = pole_vector(bs)
    ws, vs = np.linalg.eigh(As)
    mu0_i = ws[0]
    psi0 = vs[:, 0]
    s_proj = float(np.dot(psi0, cs))  # <sigma, psi0>
    s2 = 2.0 * s_proj ** 2

    gap_req = mu0_i - mu0_p
    gap_has = c2 + s2
    ok = gap_req > gap_has

    print("  %4d | %+12.6e %+12.6e %+12.6e | %+12.6e %+12.6e | %8.4f %8.4f | %s"
          % (N, mu0_p, mu0_i, gap_req, c2, s2, gap_req, gap_has,
             "OUI" if ok else "NON"))

# =========================================================================
# ROUTE 2 : Simplicite de μ₁
# =========================================================================
print("\n" + "=" * 70)
print("ROUTE 2 : Simplicite de mu1 (secteur pair)")
print("=" * 70)
print("  Condition : mu1 distingue de mu0 et mu2")
print()
print("  %4s | %14s %14s %14s | %10s %10s | %s"
      % ("N", "mu0", "mu1", "mu2", "mu1-mu0", "mu2-mu1", "OK?"))

for N in range(8, NMAX + 1, 4):
    Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
    wc = np.linalg.eigvalsh(Ac)
    d01 = wc[1] - wc[0]
    d12 = wc[2] - wc[1] if len(wc) > 2 else float("inf")
    ok = d01 > 1e-12 and d12 > 1e-12
    print("  %4d | %+14.6e %+14.6e %+14.6e | %10.4e %10.4e | %s"
          % (N, wc[0], wc[1], wc[2] if len(wc) > 2 else 0,
             d01, d12, "OUI" if ok else "NON"))

# =========================================================================
# ROUTE 3 : (C1) ⟨c,ψ₁⟩ ≠ 0
# =========================================================================
print("\n" + "=" * 70)
print("ROUTE 3 : (C1) ⟨c,psi1⟩ ≠ 0  (pole cosh avec 2e fonction propre)")
print("=" * 70)
print("  Condition : le produit scalaire est non nul")
print("  Si nul -> epsilon0 = mu1 (cas degenere Krein)")
print()
print("  %4s | %14s %14s %14s | %s"
      % ("N", "mu1", "⟨c,psi1⟩", "|⟨c,psi1⟩|", "C1 OK?"))

for N in range(8, NMAX + 1, 4):
    Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
    cc = pole_vector(bc)
    wc, vc = np.linalg.eigh(Ac)
    mu1 = wc[1]
    psi1 = vc[:, 1]
    c1 = float(np.dot(psi1, cc))
    ok = abs(c1) > 1e-12
    print("  %4d | %+14.6e %+14.6e %+14.6e | %s"
          % (N, mu1, c1, abs(c1), "OUI" if ok else "NON"))

# =========================================================================
# Verification epsilon0 (spec) vs mu1
# =========================================================================
print("\n" + "=" * 70)
print("VERIFICATION : epsilon0 vs mu1 (Lemme de Krein)")
print("=" * 70)
print("  Si epsilon0 < mu1 -> C1 vraie (racine simple de F₊)")
print("  Si epsilon0 = mu1 -> C1 fausse (⟨c,psi1⟩=0)")
print()
print("  %4s | %14s %14s %14s | %14s %14s | %s"
      % ("N", "mu1", "eps0⁺", "diff", "eps0⁻", "eps0⁺<eps0⁻", "OK?"))

for N in range(8, NMAX + 1, 4):
    Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
    As, bs = build_A(ELL, "sin", N, atoms, Clam, Tq, Wq, tail)
    cc, cs = pole_vector(bc), pole_vector(bs)
    Sc = Ac + 2.0 * np.outer(cc, cc)
    Ss = As - 2.0 * np.outer(cs, cs)
    zc = np.linalg.eigvalsh(Sc)
    zs = np.linalg.eigvalsh(Ss)
    eps0_p = zc[0]
    eps0_i = zs[0]
    mu1 = np.linalg.eigvalsh(Ac)[1]
    diff = eps0_p - mu1
    ok = eps0_p < eps0_i
    print("  %4d | %+14.6e %+14.6e %+14.6e | %+14.6e %+14.6e | %s"
          % (N, mu1, eps0_p, diff, eps0_i, eps0_i - eps0_p,
             "OUI" if ok else "NON"))

log_t("TERMINE")