#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Test specifique de la parite : epsilon0_pair < epsilon0_impair ?

Teste plusieurs lambda, plusieurs N, regarde :
  - convergence de eps0^+ et eps0^- avec N
  - ecart spectral eps0^- - eps0^+
  - signe de l'ecart
  - stabilite quand N grandit

Usage:
   python3 test_parite.py [lambda] [Nmax]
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

print("\n" + "=" * 70)
print("TEST PARITE : epsilon0^+ < epsilon0^- ?")
print("=" * 70)
print("  Operateur A_lambda = A_geo + 2|c><c| - 2|sigma><sigma|")
print("  Secteur pair: +2|c><c| (releve)")
print("  Secteur impair: -2|sigma><sigma| (abaisse)")
print("  Parite vraie si eps0^+ < eps0^- (fondamental pair)")
print()

print("  %4s | %14s %14s %14s | %14s %14s | %s"
      % ("N", "eps0^+", "eps0^-", "eps0^- - eps0^+",
         "mu0^+ (geo)", "mu0^- (geo)", "Parite OK?"))
print("  " + "-" * 88)

for N in range(8, NMAX + 1, 4):
    Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
    As, bs = build_A(ELL, "sin", N, atoms, Clam, Tq, Wq, tail)
    cc, cs = pole_vector(bc), pole_vector(bs)

    # Operateur spec = geo + perturbation
    Sc = Ac + 2.0 * np.outer(cc, cc)
    Ss = As - 2.0 * np.outer(cs, cs)

    # Spectres
    wc = np.linalg.eigvalsh(Ac)  # geo pair
    ws = np.linalg.eigvalsh(As)  # geo impair
    zc = np.linalg.eigvalsh(Sc)  # spec pair
    zs = np.linalg.eigvalsh(Ss)  # spec impair

    eps0_p = zc[0]
    eps0_i = zs[0]
    mu0_p = wc[0]
    mu0_i = ws[0]
    ok = eps0_p < eps0_i

    print("  %4d | %+14.6e %+14.6e %+14.6e | %+14.6e %+14.6e | %s"
          % (N, eps0_p, eps0_i, eps0_i - eps0_p,
             mu0_p, mu0_i, "OUI" if ok else "NON"))

# Dernier N : vecteurs propres
print("\n" + "=" * 70)
print("VEUTEURS PROPRES (dernier N = %d)" % N)
print("=" * 70)

Ac, bc = build_A(ELL, "cos", N, atoms, Clam, Tq, Wq, tail)
As, bs = build_A(ELL, "sin", N, atoms, Clam, Tq, Wq, tail)
cc, cs = pole_vector(bc), pole_vector(bs)
Sc = Ac + 2.0 * np.outer(cc, cc)
Ss = As - 2.0 * np.outer(cs, cs)

zc, uc = np.linalg.eigh(Sc)
zs, us = np.linalg.eigh(Ss)

# Reconstruction des fonctions propres sur un maillage
S = np.linspace(-ELL, ELL, 2001)
S2 = np.linspace(0, ELL, 1001)

phi0 = np.zeros_like(S)  # fondamental pair
for ii, j in enumerate(bc.idx):
    phi0 += uc[ii, 0] * bc.eval(j, S)

psi0 = np.zeros_like(S2)  # fondamental impair (sur [0,ell])
for ii, j in enumerate(bs.idx):
    psi0 += us[ii, 0] * bs.eval(j, S2)

# Normaliser signe
if phi0[len(phi0) // 2] < 0:
    phi0 = -phi0
if psi0[0] < 0:
    psi0 = -psi0

print("  Fondamental pair (phi0) : min=%+.4e  max=%+.4e  centre=%+.4e  -> %s"
      % (phi0.min(), phi0.max(), phi0[len(phi0)//2],
         "POSITIF" if phi0.min() > -1e-12 else "CHANGE SIGNE"))
print("  Fondamental impair (psi0) : min=%+.4e  max=%+.4e  origine=%+.4e -> %s"
      % (psi0.min(), psi0.max(), psi0[0],
         "NUL A 0" if abs(psi0[0]) < 1e-12 else "NON NUL A 0"))

# Calcul de <c,phi0> et <sigma,psi0>
xs, ws = np.polynomial.legendre.leggauss(400)
Sg = ELL * xs
Wg = ELL * ws

phi0_g = np.zeros_like(Sg)
for ii, j in enumerate(bc.idx):
    phi0_g += uc[ii, 0] * bc.eval(j, Sg)
c_proj = float(np.dot(Wg, phi0_g * np.cosh(Sg / 2.0)))

psi0_g = np.zeros_like(Sg)
for ii, j in enumerate(bs.idx):
    psi0_g += us[ii, 0] * bs.eval(j, Sg)
s_proj = float(np.dot(Wg, psi0_g * np.sinh(Sg / 2.0)))

print("  <c,phi0> = %+.4e  |<c,phi0>| = %+.4e" % (c_proj, abs(c_proj)))
print("  <sigma,psi0> = %+.4e  |<sigma,psi0>| = %+.4e" % (s_proj, abs(s_proj)))
print()
print("  Contribution a l'ecart de parite :")
print("    2<c,phi0>^2 = %+.4e  (releve le secteur pair)" % (2.0 * c_proj**2))
print("    2<sigma,psi0>^2 = %+.4e  (abaisse le secteur impair)" % (2.0 * s_proj**2))
print("    Delta = eps0^- - eps0^+ = %+.4e" % (zs[0] - zc[0]))

log_t("TERMINE")
