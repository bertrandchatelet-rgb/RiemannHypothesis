#!/usr/bin/env python3
"""test_annexe_E.py — validation numérique du plan de l'annexe E.

Vérifie, sur des tirages aléatoires, les identités exactes de [2] §5
(Connes–van Suijlekom, « Quadratic Forms, Real Zeros and Echoes of the
Spectral Action », CMP 406:312 (2025)) :

  (L5.1)  Q gamma = gamma Q        et   DQ - QD = |beta><eta| - |eta><beta|
  (L5.2)  QDxi = -beta,   D' = D - |Dxi><eta|  auto-adjoint pour <.|.>_Q
  (L5.3)  P(s) = sum_k xi_k prod_{j!=k} (j - s)  =  +- prod_j (lambda_j - s)
          ou les lambda_j sont les valeurs propres de D'' (quotient R^n / R xi)
  (T5.6)  toutes les racines de P sont reelles

Matrices de la forme (11) : q_ii = a_i , q_ij = (b_i - b_j)/(i - j) ,
avec a paire, b impaire.  On force ker Q = R xi (dim 1) en decalant
a_i -> a_i + c (c = -lambda_min) ; la forme (11) est preservee.

Usage : python3 test_annexe_E.py [--draws 200] [--maxN 5]
Sortie : lignes [TEST] ... PASS/FAIL, code de sortie 0 si tout passe.
"""
import argparse
import sys

import numpy as np


def build(N, a, b):
    """Matrice (11) de taille 2N+1, labels -N..N."""
    lab = np.arange(-N, N + 1)
    n = 2 * N + 1
    Q = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            Q[i, j] = a[i] if i == j else (b[i] - b[j]) / (lab[i] - lab[j])
    return 0.5 * (Q + Q.T), lab


def P_coeffs(lab, xi):
    """Coefficients de P(s) = sum_k xi_k prod_{j != k} (j - s)."""
    n = len(lab)
    co = np.zeros(n)
    for k in range(n):
        p = np.array([1.0])
        for j in range(n):
            if j != k:
                p = np.convolve(p, [1.0, -lab[j]])
        co = co + xi[k] * p
    return co


def check_routeA(max_trials=200):
    """Bloc 2 — §4.2 Step 2 est FAUX dans la base trigonometrique.

    Pour une troncature de Toeplitz (symboles c_m reels pairs), on decale
    M -> M - lambda_min (Toeplitz conserve) ; le vecteur propre minimal v
    verifie bien Corollaire 1.1 (racines de Q(w)=sum v_k w^k sur |w|=1,
    c'est le point (A3) du plan). Mais les zeros de eta_hat_N, donnes par

        eta_hat_N(z) = (sin(pi L z)/pi) * sum_k (-1)^k v_k /(k/L + z),

    ne sont PAS reels : le facteur sinc est additif, non multiplicatif, donc
    « racines sur le cercle » ne se transporte pas en « zeros reels ».
    On exhibe le contre-exemple et on verifie la formule par evaluation directe.
    """
    rng = np.random.default_rng(2)
    n = 5
    worst = 0.0
    example = None
    example_v = None
    for _ in range(max_trials):
        cm = {m: rng.normal() for m in range(-(n - 1), n)}
        cm[0] = sum(abs(x) for m, x in cm.items() if m != 0) + 1.0
        M = np.zeros((n, n))
        for i in range(n):
            for j in range(n):
                M[i, j] = cm.get(i - j, 0.0)
        M = 0.5 * (M + M.T)
        shift = -np.linalg.eigvalsh(M)[0]
        w, V = np.linalg.eigh(M + shift * np.eye(n))
        if not (abs(w[0]) < 1e-9 and w[1] > 1e-3):
            continue
        v = V[:, 0] / np.linalg.norm(V[:, 0])
        # (A3) Corollaire 1.1 : racines de Q(w) = sum v_k w^k sur le cercle
        q = np.roots(v[::-1])
        assert np.max(np.abs(np.abs(q) - 1)) < 1e-8
        # zeros de eta_hat_N : racines de Ptilde(s) = sum_k (-1)^k v_k prod_{j!=k}(s+j)
        co = np.zeros(n)
        for k in range(n):
            p = np.array([1.0])
            for j in range(n):
                if j != k:
                    p = np.convolve(p, [1.0, j])
            co = co + (-1) ** k * v[k] * p
        r = np.roots(co)
        im = float(np.max(np.abs(r.imag)))
        if im > worst:
            worst, example, example_v = im, r[np.argmax(np.abs(r.imag))], v.copy()
    # verification de la formule de transfert au point trouve
    z = example
    terms = np.array([(-1) ** k * example_v[k] / (k + z) for k in range(n)])
    direct = (np.sin(np.pi * z) / np.pi) * np.sum(terms)
    scale = abs(np.sin(np.pi * z) / np.pi) * np.max(np.abs(terms))
    return worst, z, abs(direct) / scale


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--draws", type=int, default=200)
    ap.add_argument("--maxN", type=int, default=5)
    ap.add_argument("--routeA", action="store_true",
                    help="exhiber aussi le contre-exemple a 4.2 Step 2 (base trigonometrique)")
    args = ap.parse_args()

    rng = np.random.default_rng(20261130)
    used = even = odd = 0
    worst_im = worst_id = worst_qadj = worst_c16 = 0.0
    worst_qdxi = worst_dxi = 0.0

    for N in range(1, args.maxN + 1):
        n = 2 * N + 1
        lab = np.arange(-N, N + 1)
        labf = lab.astype(float)
        gam = np.array([np.argwhere(lab == -l)[0, 0] for l in lab])
        for _ in range(args.draws):
            a = rng.normal(size=n)
            a = 0.5 * (a + a[::-1])                     # a paire
            b = rng.normal(size=n)
            b = 0.5 * (b - b[::-1])                     # b impaire

            Q, _ = build(N, a, b)
            c = -np.linalg.eigvalsh(Q)[0]
            Qc, _ = build(N, a + c, b)                  # Qc >= 0, forme (11)
            w, V = np.linalg.eigh(Qc)
            if not (abs(w[0]) < 1e-10 and w[1] > 1e-6):
                continue                                # noyau != 1 dimension
            used += 1

            xi = V[:, 0]
            if np.max(np.abs(xi - xi[gam])) > 1e-8:
                odd += 1                                # noyau impair : hors Thm 5.6
                continue
            if abs(np.sum(xi)) < 1e-8:
                continue
            even += 1
            xi = xi / np.sum(xi)                        # <eta|xi> = 1

            D = np.diag(labf)
            # (L5.1) relation de commutation
            lhs = D @ Qc - Qc @ D
            rhs = np.outer(b, np.ones(n)) - np.outer(np.ones(n), b)
            worst_c16 = max(worst_c16,
                            np.max(np.abs(lhs - rhs)) / max(1.0, np.max(np.abs(rhs))))

            # (L5.2) QDxi = -beta  et  D' Q-auto-adjoint
            # Test matriciel exact : <.|.>_Q auto-adjoint <=> Qc @ Dp symetrique.
            # (Une forme bilineaire evaluee sur des residus ~ 0 est dominee par
            #  la cancellation : son erreur *relative* n'est pas significative.)
            Dp = D - np.outer(D @ xi, np.ones(n))
            A = Qc @ Dp
            worst_qadj = max(worst_qadj,
                             np.linalg.norm(A - A.T) / np.linalg.norm(A))
            worst_dxi = max(worst_dxi, np.linalg.norm(Dp @ xi) / np.linalg.norm(D @ xi))
            worst_qdxi = max(worst_qdxi,
                             np.linalg.norm(Qc @ (D @ xi) + b)
                             / (np.linalg.norm(Qc) * np.linalg.norm(D @ xi)))

            # (L5.3) spectre de D'' sur le quotient R^n / R xi
            B = np.linalg.svd(xi.reshape(1, -1))[2][1:].T.reshape(n, n - 1)
            G = B.T @ Qc @ B
            M = B.T @ (Dp.T @ Qc) @ B
            mu = np.linalg.eigvals(np.linalg.solve(G, M))
            worst_im = max(worst_im, float(np.max(np.abs(mu.imag))))
            mu = np.sort(mu.real)

            co = P_coeffs(lab, xi)
            pr = np.array([1.0])
            for m in mu:
                pr = np.convolve(pr, [1.0, -m])
            sg = 1.0 if co @ pr > 0 else -1.0
            worst_id = max(worst_id,
                           float(np.max(np.abs(co - sg * pr)) / np.max(np.abs(co))))

    ok = (worst_im < 1e-10 and worst_id < 1e-9 and worst_qadj < 1e-10
          and worst_qdxi < 1e-10 and worst_dxi < 1e-10
          and worst_c16 < 1e-10 and even > 0)
    print(f"[TEST] annexe_E draws={used} even={even} odd_skipped={odd}")
    print(f"[TEST] (L5.1) commutation  DQ-QD=|b><e|-|e><b|   rel err = {worst_c16:.2e}")
    print(f"[TEST] (L5.2) QDxi = -beta                       rel err = {worst_qdxi:.2e}")
    print(f"[TEST] (L5.2) D'xi = 0                           rel err = {worst_dxi:.2e}")
    print(f"[TEST] (L5.2) D' auto-adjoint pour <.|.>_Q      rel err = {worst_qadj:.2e}")
    print(f"[TEST] (L5.3) |Im spectre D''|                  max     = {worst_im:.2e}")
    print(f"[TEST] (L5.3) P(s) = +- prod (lambda_j - s)     rel dev = {worst_id:.2e}")
    print(f"[TEST] (T5.6) zeros de P reels : {'PASS' if ok else 'FAIL'}")

    if args.routeA:
        worst, z, resid = check_routeA()
        found = worst > 1e-3
        print(f"[TEST] routeA (contre-exemple a 4.2 Step 2)      "
              f"max|Im| = {worst:.3f}  z = {z:.4f}  rel |eta_hat(z)| = {resid:.1e}")
        print(f"[TEST] routeA : contre-exemple trouve : {'PASS' if found else 'FAIL'}")
        ok = ok and found
    return 0 if ok else 1



if __name__ == "__main__":
    sys.exit(main())
