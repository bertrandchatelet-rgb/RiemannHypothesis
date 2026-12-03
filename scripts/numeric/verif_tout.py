#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Verification numerique de TOUS les points bloquants du point (a).

Points verifies :
  P1. Lemme 3 : epsilon0^+ simple (Krein rang 1) meme sans mu1 simple ?
  P2. Parite : epsilon0^+ < epsilon0^- ?
  P3. N4 : Q^spec(1) >= 0 ?
  P4. Critere : mu0 + 2<c,phi0>^2 < mu0^- - 2<sigma,psi0>^2 ?
  P5. Valeurs propres de A_geo : mu1 est-il simple ?
  P6. (C1) : <c,psi1> != 0 ?
  P7. Convergence : les resultats dependent-ils de N ?

Usage:
   python3 verif_tout.py [lambda] [Nmax]
"""

import sys, math, time
import numpy as np

sys.path.insert(0, "/home/maths/rieman/connes")
from verif_a import (
    Basis, prime_atoms, graded_nodes, N_arch,
    c_inf_const, build_A, pole_vector, GAM4PI
)

LAM = float(sys.argv[1]) if len(sys.argv) > 1 else 13.0
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 60
ELL = math.log(LAM)
t0 = time.time()

def log_t(s):
    print("[%6.1fs] %s" % (time.time() - t0, s), flush=True)

atoms = prime_atoms(LAM)
cinf = c_inf_const()
Clam = GAM4PI + cinf + 2.0 * sum(w for _, w in atoms)
Tq, Wq = graded_nodes(0.0, 2.0 * ELL, levels=28, ng=28)
Tt, Wt = graded_nodes(2.0 * ELL, 80.0, levels=10, ng=32)
tail = float(np.dot(Wt, N_arch(Tt)))

log_t("lambda=%.4f L=%.4f atomes=%d C=%.6f" % (LAM, ELL, len(atoms), Clam))

# ========================================================================
# P0 : N4 — Q^spec(1) ≥ 0 ?
# ========================================================================
print("\n" + "=" * 70)
print("P0 : N4 — Q^spec(1) >= 0 ?")
print("=" * 70)
# Q^spec(1) = -C(lam) + 4*sinh^2(ell/2)/ell
# Car Q^geo(1) = -C(lam)  (par l'identite de Dirichlet-Levy)
# et le terme de rang 2 : 2*<1,c>^2/||1||^2 = 2*(2*sinh(ell/2))^2/(2*ell) = 4*sinh^2(ell/2)/ell
norm1_sq = 2.0 * ELL  # ||1||^2 = 2*ell
c1 = 2.0 * math.sinh(ELL / 2.0)  # <1,c> = int cosh(t/2) dt = 2*sinh(ell/2)
Qgeo_1 = -Clam
Qspec_1 = -Clam + 4.0 * math.sinh(ELL / 2.0)**2 / ELL
print("  Q^geo(1) = %+.6f" % Qgeo_1)
print("  Q^spec(1) = %+.6f" % Qspec_1)
print("  N4 = %s" % ("OK >= 0" if Qspec_1 >= -1e-12 else "NEGATIF !"))

# ========================================================================
# P1 : Lemme 3 — epsilon0^+ simple via Krein rang 1
# ========================================================================
print("\n" + "=" * 70)
print("P1 : Lemme 3 — epsilon0^+ simple (Krein rang 1)")
print("=" * 70)
print("  Selon le proposeur (Round 157) : epsilon0^+ simple meme sans mu1 simple")
print("  Car la structure rang 1 de la perturbation garantit une racine unique")
print("  de F_+(z) dans (mu0, mu1), quel que soit mu1.")
print()
print("  %4s | %14s %14s %14s | %14s %14s | %10s %s"
      % ("N", "mu0^+ (geo)", "mu1^+ (geo)", "mu2^+ (geo)",
         "eps0^+", "eps0^--eps0^+", "mu1-mu0", "mu1 simple?"))

for N in range(8, NMAX + 1, 4):
    Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
    As, bs = build_A(ELL, "sin", N, atoms, Clam, Tq, Wq, tail)
    cc, cs = pole_vector(bc), pole_vector(bs)

    Sc = Ac + 2.0 * np.outer(cc, cc)
    Ss = As - 2.0 * np.outer(cs, cs)

    wc = np.linalg.eigvalsh(Ac)
    zc = np.linalg.eigvalsh(Sc)
    zs = np.linalg.eigvalsh(Ss)

    mu0, mu1, mu2 = wc[0], wc[1], wc[2] if len(wc) > 2 else float('nan')
    eps0_p = zc[0]

    # Simplicite de mu1 : mu1 != mu0 ET mu1 != mu2
    d01 = mu1 - mu0
    d12 = mu2 - mu1 if len(wc) > 2 else float('inf')
    mu1_simple = (d01 > 1e-12) and (d12 > 1e-12)

    # Ecart spectral (verifie que eps0^+ est bien entre mu0 et mu1)
    dans_interval = (eps0_p > mu0) and (eps0_p < mu1)

    print("  %4d | %+14.6e %+14.6e %+14.6e | %+14.6e %+14.6e | %10.4e %s"
          % (N, mu0, mu1, mu2, eps0_p, zs[0] - eps0_p,
             d01, "OUI" if mu1_simple else "NON"))

# ========================================================================
# P2 : Parite — epsilon0^+ < epsilon0^- ?
# ========================================================================
print("\n" + "=" * 70)
print("P2 : PARITE — epsilon0^+ < epsilon0^- ?")
print("=" * 70)
print("  %4s | %14s %14s %14s | %14s %14s | %s"
      % ("N", "eps0^+(spec)", "eps0^-(spec)", "ecart",
         "mu0^+(geo)", "mu0^-(geo)", "Parite?"))

for N in range(8, NMAX + 1, 4):
    Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
    As, bs = build_A(ELL, "sin", N, atoms, Clam, Tq, Wq, tail)
    cc, cs = pole_vector(bc), pole_vector(bs)

    Sc = Ac + 2.0 * np.outer(cc, cc)
    Ss = As - 2.0 * np.outer(cs, cs)

    wc = np.linalg.eigvalsh(Ac)
    ws = np.linalg.eigvalsh(As)
    zc = np.linalg.eigvalsh(Sc)
    zs = np.linalg.eigvalsh(Ss)

    eps0_p, eps0_i = zc[0], zs[0]
    mu0_p, mu0_i = wc[0], ws[0]
    ok = eps0_p < eps0_i

    print("  %4d | %+14.6e %+14.6e %+14.6e | %+14.6e %+14.6e | %s"
          % (N, eps0_p, eps0_i, eps0_i - eps0_p,
             mu0_p, mu0_i, "OUI" if ok else "NON"))

# ========================================================================
# P3 : Critere de parite — mu0 + 2<c,phi0>^2 < mu0^- - 2<sigma,psi0>^2 ?
# ========================================================================
print("\n" + "=" * 70)
print("P3 : Critere de parite (Route 1)")
print("    mu0 + 2<c,phi0>^2 < mu0^- - 2<sigma,psi0>^2 ?")
print("=" * 70)
print("  %4s | %14s %14s %14s | %14s %14s | %14s %14s | %s"
      % ("N", "mu0^+", "2<c>^2", "mu0^+ + 2<c>^2",
         "mu0^-", "2<sigma>^2", "mu0^--2<sigma>^2", "ecart", "OK?"))

for N in range(8, NMAX + 1, 4):
    Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
    As, bs = build_A(ELL, "sin", N, atoms, Clam, Tq, Wq, tail)
    cc, cs = pole_vector(bc), pole_vector(bs)

    wc, vc = np.linalg.eigh(Ac)
    ws, vs = np.linalg.eigh(As)

    mu0_p = wc[0]
    mu0_i = ws[0]
    phi0 = vc[:, 0]
    psi0 = vs[:, 0]

    c2 = 2.0 * float(np.dot(phi0, cc))**2
    s2 = 2.0 * float(np.dot(psi0, cs))**2

    gauche = mu0_p + c2
    droite = mu0_i - s2
    ecart = gauche - droite

    print("  %4d | %+14.6e %+14.6e %+14.6e | %+14.6e %+14.6e | %+14.6e %+14.6e | %s"
          % (N, mu0_p, c2, gauche, mu0_i, s2, droite, ecart,
             "OUI" if gauche < droite else "NON"))

# ========================================================================
# P4 : (C1) <c,psi1> != 0 ?
# ========================================================================
print("\n" + "=" * 70)
print("P4 : (C1) <c,psi1> != 0 ?")
print("=" * 70)
print("  %4s | %14s %14s %14s | %s"
      % ("N", "mu1", "<c,psi1>", "|<c,psi1>|", "C1 OK?"))

for N in range(8, NMAX + 1, 4):
    Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
    cc = pole_vector(bc)
    wc, vc = np.linalg.eigh(Ac)
    mu1 = wc[1] if len(wc) > 1 else float('nan')
    psi1 = vc[:, 1] if len(wc) > 1 else np.array([0.0])
    c1 = float(np.dot(psi1, cc))
    ok = abs(c1) > 1e-12
    print("  %4d | %+14.6e %+14.6e %+14.6e | %s"
          % (N, mu1, c1, abs(c1), "OUI" if ok else "NON"))

# ========================================================================
# P5 : Delta = eps0^- - eps0^+ en fonction de lambda
# ========================================================================
print("\n" + "=" * 70)
print("P5 : Delta = eps0^- - eps0^+ selon N (convergence)")
print("=" * 70)
print("  %4s | %14s %14s %14s %14s"
      % ("N", "eps0^+", "eps0^-", "Delta", "|Delta|/|eps0^+|"))

vals = []
for N in range(8, NMAX + 1, 4):
    Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
    As, bs = build_A(ELL, "sin", N, atoms, Clam, Tq, Wq, tail)
    cc, cs = pole_vector(bc), pole_vector(bs)
    Sc = Ac + 2.0 * np.outer(cc, cc)
    Ss = As - 2.0 * np.outer(cs, cs)
    zc = np.linalg.eigvalsh(Sc)
    zs = np.linalg.eigvalsh(Ss)
    eps0_p, eps0_i = zc[0], zs[0]
    delta = eps0_i - eps0_p
    ratio = abs(delta) / max(abs(eps0_p), 1e-30)
    print("  %4d | %+14.6e %+14.6e %+14.6e %14.6e"
          % (N, eps0_p, eps0_i, delta, ratio))
    vals.append((N, eps0_p, eps0_i, delta))

# Tendances
if len(vals) >= 3:
    print()
    print("  Tendances (derniers N):")
    for N, ep, ei, d in vals[-3:]:
        print("    N=%d : eps0^+=%+.4e  eps0^-=%+.4e  delta=%+.4e" % (N, ep, ei, d))
    print()
    if vals[-1][3] < 0:
        print("  => Delta NEGATIF pour N=%d. Parite INVERSEE." % vals[-1][0])
    else:
        print("  => Delta POSITIF pour N=%d. Parite OK." % vals[-1][0])

log_t("TERMINE")
