# -*- coding: utf-8 -*-
"""Point (a) : verification de l'IDENTITE DE DIRICHLET-LEVY pour QW_lambda.

Identite annoncee (Lemme 1) : pour G reelle a support dans I=[-l,l], l=log(lambda),

  QW_lambda(G,G) = (1/2) \int\int |G(s)-G(s-t)|^2 ds dM_lambda(t) - C(lambda) ||G||^2

avec  M_lambda = N(t)dt + sum_{n <= lambda^2} Lambda(n) n^{-1/2} (delta_{log n}+delta_{-log n}),
      N(t) = e^{-|t|/2}/(1-e^{-2|t|}) > 0,
      C(lambda) = gamma + log(4 pi) + c_inf + 2 sum_{n<=lambda^2} Lambda(n) n^{-1/2},
      c_inf = 2 \int_0^infty (1-e^{-t/2}) N(t) dt.

Consequence : A_lambda + C(lambda) est le generateur de Dirichlet (tue hors de I)
d'un processus de Levy de saut de mesure M_lambda >= 0 : structure de Metzler
(hors-diagonale <= 0), d'ou Perron-Frobenius.

Tests :
  T1  formules fermees des correlations vs quadrature directe ; parite en t
  T2  identite exacte : membre de gauche (formules (9),(10) de l'article, avec
      regularisation) vs membre de droite (forme de Dirichlet), sur des G aleatoires
  T3  spectre NON CONTRAINT de A_lambda dans les secteurs pair/impair,
      via la representation de Dirichlet (sans regularisation) : valeur de
      epsilon(lambda), trou spectral, parite et POSITIVITE du fondamental
"""
import numpy as np
import math
import sys

GAMMA = 0.57721566490153286061
GAM4PI = GAMMA + math.log(4.0 * math.pi)


# ----------------------------------------------------------------- outils
def primes_upto(n):
    if n < 2:
        return []
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def prime_atoms(lam):
    """[(log n, Lambda(n) n^{-1/2})] pour 2 <= n <= lambda^2, n = p^m."""
    X = lam * lam
    out = []
    for p in primes_upto(int(math.floor(X)) + 1):
        lp = math.log(p)
        m = 1
        while p ** m <= X + 1e-12:
            out.append((m * lp, lp * p ** (-0.5 * m)))
            m += 1
    return sorted(out)


def N_arch(t):
    """N(t) = e^{-t/2}/(1-e^{-2t}), t > 0 ; stable pour t petit."""
    t = np.asarray(t, dtype=float)
    out = np.empty_like(t)
    big = t > 1e-6
    tb = t[big]
    out[big] = np.exp(-tb / 2.0) / (1.0 - np.exp(-2.0 * tb))
    ts = t[~big]
    # 1/(2t) * (1 - t/2 + ...) * (1 + t + ...)  ->  serie
    out[~big] = 1.0 / (2.0 * ts) + 0.25 + 0.0 * ts
    return out


def graded_nodes(a, b, levels=26, ng=24):
    """Maillage gradue geometriquement vers a, + Gauss-Legendre sur chaque sous-intervalle."""
    xs, ws = np.polynomial.legendre.leggauss(ng)
    edges = [a] + [a + (b - a) * 2.0 ** (-k) for k in range(levels, -1, -1)]
    T, W = [], []
    for i in range(len(edges) - 1):
        lo, hi = edges[i], edges[i + 1]
        T.append(0.5 * (hi - lo) * xs + 0.5 * (hi + lo))
        W.append(0.5 * (hi - lo) * ws)
    return np.concatenate(T), np.concatenate(W)


def c_inf_const():
    """c_inf = 2 \int_0^infty (1-e^{-t/2}) N(t) dt."""
    T1, W1 = graded_nodes(0.0, 40.0, levels=30, ng=32)
    v = (1.0 - np.exp(-T1 / 2.0)) * N_arch(T1)
    return 2.0 * float(np.dot(W1, v))


# ------------------------------------------------- base trigonometrique
class Basis:
    """Base orthonormee de L^2([-l,l]) : secteur 'cos' (pair) ou 'sin' (impair)."""

    def __init__(self, ell, sector, N):
        self.ell, self.sector, self.N = ell, sector, N
        if sector == "cos":
            self.idx = list(range(N))                    # j = 0..N-1
        else:
            self.idx = list(range(1, N + 1))             # j = 1..N

    def omega(self, j):
        return math.pi * j / self.ell

    def norm_c(self, j):
        return 1.0 / math.sqrt(2.0 * self.ell) if j == 0 else 1.0 / math.sqrt(self.ell)

    def eval(self, j, t):
        t = np.asarray(t, dtype=float)
        inside = (t >= -self.ell) & (t <= self.ell)
        f = np.cos(self.omega(j) * t) if self.sector == "cos" else np.sin(self.omega(j) * t)
        return self.norm_c(j) * f * inside

    # ------- correlation C_{jk}(t) = \int e_j(s) e_k(s-t) ds, t >= 0, forme fermee
    def corr(self, j, k, t):
        ell = self.ell
        t = np.asarray(t, dtype=float)
        A = -ell + t
        B = np.full_like(t, ell)
        wj, wk = self.omega(j), self.omega(k)
        c = self.norm_c(j) * self.norm_c(k) * 0.5

        def Icos(al, be):
            al = float(al)
            if abs(al) < 1e-15:
                return (B - A) * np.cos(be)
            return (np.sin(al * B + be) - np.sin(al * A + be)) / al

        term1 = Icos(wj - wk, wk * t)
        term2 = Icos(wj + wk, -wk * t)
        s = term1 + term2 if self.sector == "cos" else term1 - term2
        out = c * s
        return np.where(t <= 2.0 * ell, out, 0.0)

    def corr_sym(self, j, k, t):
        return 0.5 * (self.corr(j, k, t) + self.corr(k, j, t))


# ------------------------------------------------------------------- T1
def test_T1(ell):
    print("\n=== T1 : correlations (forme fermee vs quadrature) ===")
    err = 0.0
    for sector in ("cos", "sin"):
        b = Basis(ell, sector, 6)
        for j in b.idx[:4]:
            for k in b.idx[:4]:
                for t in (0.0, 0.3 * ell, ell, 1.7 * ell):
                    xs, ws = np.polynomial.legendre.leggauss(4000)
                    lo, hi = -ell + t, ell
                    if hi <= lo:
                        continue
                    S = 0.5 * (hi - lo) * xs + 0.5 * (hi + lo)
                    Wq = 0.5 * (hi - lo) * ws
                    num = float(np.dot(Wq, b.eval(j, S) * b.eval(k, S - t)))
                    clo = float(b.corr(j, k, np.array([t]))[0])
                    err = max(err, abs(num - clo))
    print("  ecart max |ferme - quadrature| = %.2e" % err)
    # parite en t : C_{jk}(-t) =? C_{jk}(t)
    b = Basis(ell, "cos", 6)
    e2 = 0.0
    for j in b.idx[:4]:
        for k in b.idx[:4]:
            for t in (0.4 * ell, 1.3 * ell):
                xs, ws = np.polynomial.legendre.leggauss(4000)
                lo, hi = -ell, ell - t
                S = 0.5 * (hi - lo) * xs + 0.5 * (hi + lo)
                Wq = 0.5 * (hi - lo) * ws
                cm = float(np.dot(Wq, b.eval(j, S) * b.eval(k, S + t)))
                cp = float(b.corr(j, k, np.array([t]))[0])
                e2 = max(e2, abs(cm - cp))
    print("  ecart max |C(-t) - C(t)| (secteur pair) = %.2e  -> C est PAIRE en t" % e2)
    return err


# ------------------------------------------------------------------- T2
def weil_lhs(G, ell, atoms, Tq, Wq):
    """-sum_v W_v(G) par les formules (9),(10) de l'article (avec regularisation)."""
    G0 = G(np.array([0.0]))[0]
    val = -GAM4PI * G0
    integ = (G(Tq) - G0 * np.exp(-Tq / 2.0)) * N_arch(Tq)
    val += -2.0 * float(np.dot(Wq, integ))
    for (tt, w) in atoms:
        val += -2.0 * w * float(G(np.array([tt]))[0])
    return val


def dirichlet_rhs(G, ell, atoms, Tq, Wq, Clam):
    """(1/2)\int\int|G(s)-G(s-t)|^2 ds dM - C(lambda)||G||^2, ecrit via G=autocorrelation."""
    G0 = G(np.array([0.0]))[0]
    val = 2.0 * float(np.dot(Wq, (G0 - G(Tq)) * N_arch(Tq)))
    for (tt, w) in atoms:
        val += 2.0 * w * (G0 - float(G(np.array([tt]))[0]))
    return val - Clam * G0


def test_T2(lam, ell, atoms, Clam, seed=0):
    print("\n=== T2 : identite exacte (Lemme 1) ===")
    rng = np.random.default_rng(seed)
    Tq, Wq = graded_nodes(0.0, 40.0, levels=30, ng=32)
    ng = 20001
    S = np.linspace(-ell, ell, ng)
    for trial in range(3):
        # F reelle aleatoire (combinaison trigonometrique), G = autocorrelation de F
        nb = 7
        a = rng.normal(size=nb)
        bb = rng.normal(size=nb)

        def F(x, a=a, bb=bb):
            x = np.asarray(x, dtype=float)
            out = np.zeros_like(x)
            for m in range(nb):
                out += a[m] * np.cos(math.pi * m * x / ell) + bb[m] * np.sin(math.pi * m * x / ell)
            return out * ((x >= -ell) & (x <= ell))

        Fv = F(S)
        h = S[1] - S[0]

        def G(t, Fv=Fv, h=h, S=S):
            t = np.asarray(t, dtype=float)
            out = np.empty_like(t)
            for i, tt in enumerate(t.ravel()):
                Sh = S - tt
                Fs = F(Sh)
                out.ravel()[i] = np.trapezoid(Fv * Fs, S) if hasattr(np, "trapezoid") \
                    else np.trapz(Fv * Fs, S)
            return out

        lhs = weil_lhs(G, ell, atoms, Tq, Wq)
        rhs = dirichlet_rhs(G, ell, atoms, Tq, Wq, Clam)
        print("  essai %d : LHS=%+.10e  RHS=%+.10e  ecart rel=%.2e"
              % (trial, lhs, rhs, abs(lhs - rhs) / max(1e-300, abs(lhs))))


# ------------------------------------------------------------------- T3
def build_A(ell, sector, N, atoms, Clam, Tq, Wq, tail):
    b = Basis(ell, sector, N)
    n = len(b.idx)
    A = np.zeros((n, n))
    for ii, j in enumerate(b.idx):
        for kk in range(ii, n):
            k = b.idx[kk]
            d = 1.0 if j == k else 0.0
            Cs = b.corr_sym(j, k, Tq)
            v = 2.0 * float(np.dot(Wq, (d - Cs) * N_arch(Tq)))
            v += 2.0 * d * tail
            for (tt, w) in atoms:
                cs = float(b.corr_sym(j, k, np.array([tt]))[0])
                v += 2.0 * w * (d - cs)
            v -= Clam * d
            A[ii, kk] = A[kk, ii] = v
    return A, b


def pole_vector(b):
    """c_j = \\int e_j(t) cosh(t/2) dt (secteur pair) ou \\int e_j(t) sinh(t/2) dt (impair)."""
    ell = b.ell
    xs, ws = np.polynomial.legendre.leggauss(400)
    S = ell * xs
    W = ell * ws
    out = np.zeros(len(b.idx))
    for ii, j in enumerate(b.idx):
        w = np.cosh(S / 2.0) if b.sector == "cos" else np.sinh(S / 2.0)
        out[ii] = float(np.dot(W, b.eval(j, S) * w))
    return out


def test_T3(lam, ell, atoms, Clam, Nlist):
    print("\n=== T3 : spectre NON CONTRAINT de A_lambda (lambda=%.6f, l=%.6f) ===" % (lam, ell))
    Tq, Wq = graded_nodes(0.0, 2.0 * ell, levels=28, ng=28)
    Tt, Wt = graded_nodes(2.0 * ell, 80.0, levels=10, ng=32)
    tail = float(np.dot(Wt, N_arch(Tt)))
    print("  C(lambda) = %.10f   (nb d'atomes premiers = %d)" % (Clam, len(atoms)))
    print("\n  A_W = -sum_v W_v  (noyau -Wtilde, structure de Metzler exacte)")
    print("  A_S = A_W + termes de poles (noyau -Wtilde + 2cosh((x-y)/2))")
    print("\n  %4s | %14s %14s %14s | %14s %14s %14s"
          % ("N", "eps_W_pair", "eig1_W_pair", "eps_W_impair",
             "eps_S_pair", "eig1_S_pair", "eps_S_impair"))
    last = None
    for N in Nlist:
        Ac, bc = build_A(ell, "cos", N, atoms, Clam, Tq, Wq, tail)
        As, bs = build_A(ell, "sin", N, atoms, Clam, Tq, Wq, tail)
        cc, cs = pole_vector(bc), pole_vector(bs)
        Sc = Ac + 2.0 * np.outer(cc, cc)      # secteur pair : rang 1 POSITIF
        Ss = As - 2.0 * np.outer(cs, cs)      # secteur impair : rang 1 NEGATIF
        wc, vc = np.linalg.eigh(Ac)
        ws = np.linalg.eigvalsh(As)
        zc, uc = np.linalg.eigh(Sc)
        zs = np.linalg.eigvalsh(Ss)
        print("  %4d | %+14.6e %+14.6e %+14.6e | %+14.6e %+14.6e %+14.6e"
              % (N, wc[0], wc[1], ws[0], zc[0], zc[1], zs[0]))
        last = (wc, vc, bc, zc, uc)
    for tag, vecs, idx in (("A_W", last[1], 0), ("A_S", last[4], 0)):
        bc = last[2]
        S = np.linspace(-ell, ell, 4001)
        phi = np.zeros_like(S)
        for ii, j in enumerate(bc.idx):
            phi += vecs[ii, idx] * bc.eval(j, S)
        if phi[len(phi) // 2] < 0:
            phi = -phi
        pos = phi.min() > -1e-8 * np.max(np.abs(phi))
        print("  fondamental pair de %s : min=%+.5e max=%+.5e -> %s"
              % (tag, phi.min(), phi.max(), "POSITIF" if pos else "CHANGE DE SIGNE"))


# ------------------------------------------------------------------ main
if __name__ == "__main__":
    lam = float(sys.argv[1]) if len(sys.argv) > 1 else math.sqrt(13.0)
    Nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    ell = math.log(lam)
    atoms = prime_atoms(lam)
    cinf = c_inf_const()
    Clam = GAM4PI + cinf + 2.0 * sum(w for _, w in atoms)
    print("lambda=%.6f  l=log(lambda)=%.6f  lambda^2=%.4f" % (lam, ell, lam * lam))
    print("c_inf = %.12f    gamma+log4pi = %.12f" % (cinf, GAM4PI))
    test_T1(ell)
    test_T2(lam, ell, atoms, Clam)
    Nl = [n for n in (8, 16, 24, 32, 40, 56, 72) if n <= Nmax]
    test_T3(lam, ell, atoms, Clam, Nl)
