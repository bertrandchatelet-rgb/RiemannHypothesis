# -*- coding: utf-8 -*-
"""Test de la constante C(lambda) du Round 131 :
A_lambda + C(lambda).I a-t-il un spectre >= 0 (mode constant inclus) ?

Reprend la construction de explore_a.py (côté géométrique de la formule
explicite, eq. (10)-(11) de arXiv:2602.04022) et translaté par
C(lam) = gamma + log(8 pi) + pi/2 + 2 sum_{2<=n<=lam^2} Lambda(n) n^{-1/2}.
"""
import numpy as np
import math
import sys
import time

EULER = 0.5772156649015328606
# arguments flexibles : --lambdas 50 100 200 400 | --lambdas 50,100 | positionnel "50,100" N NU
_ARGS = sys.argv[1:]
def _take_flag(name, default):
    if name in _ARGS:
        i = _ARGS.index(name)
        toks = _ARGS[i + 1:]
        vals = []
        for t in toks:
            if t.startswith("--"):
                break
            vals.extend(t.split(","))
        return vals or default
    return default

_lams = _take_flag("--lambdas", None)
if _lams is None and _ARGS and not _ARGS[0].startswith("--"):
    # positionnel : liste virgulée OU liste espacée (tokens numériques consécutifs)
    _lams = _ARGS[0].split(",")
    if len(_ARGS) > 1 and _ARGS[1].replace(".", "", 1).isdigit() and "," not in _ARGS[0]:
        toks = []
        for t in _ARGS:
            if t.replace(".", "", 1).lstrip("-").isdigit():
                toks.append(t)
            else:
                break
        _lams = toks
if _lams is None:
    _lams = ["2.0", "8.0", "13.0"]
LAMBDA_LIST = [float(x) for x in _lams if x.replace(".", "", 1).lstrip("-").isdigit()]
N_DEF = int(_take_flag("--N", ["40"])[0])
NU_DEF = int(_take_flag("--NU", ["4000"])[0])
NGAPS = int(_take_flag("--ngaps", ["1"])[0])
# N et NU positionnels si présents après la liste (non numériques → flags connus)
if _ARGS and _ARGS[0] not in ("--lambdas", "--N", "--NU") and len(_ARGS) > 1 \
        and not _ARGS[1].replace(".", "", 1).lstrip("-").isdigit():
    N_DEF = int(_ARGS[1])
if _ARGS and _ARGS[0] not in ("--lambdas", "--N", "--NU") and len(_ARGS) > 2 \
        and not _ARGS[2].replace(".", "", 1).lstrip("-").isdigit():
    NU_DEF = int(_ARGS[2])

# --- globals dépendant de lambda (re-affectées par analyse) ---
L = 1.0
GAM = 0.0
PRIMES = []
U = None
du = 0.0
EXP_U = None
W_R_KER = None
trapz = getattr(np, "trapezoid", np.trapz)


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    if n >= 0:
        sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def von_mangoldt_upto(mx):
    lam = [0.0] * (mx + 1)
    isprime = [True] * (mx + 1)
    if mx >= 0:
        isprime[0] = isprime[1] = False
    for i in range(2, int(mx ** 0.5) + 1):
        if isprime[i]:
            for j in range(i * i, mx + 1, i):
                isprime[j] = False
    for p in range(2, mx + 1):
        if isprime[p]:
            lp = math.log(p)
            q = p
            while q <= mx:
                lam[q] = lp
                q *= p
    return lam


def c_lambda(lam):
    mx = int(math.floor(lam ** 2))
    lamv = von_mangoldt_upto(mx)
    s = sum(lamv[n] * n ** (-0.5) for n in range(2, mx + 1))
    return EULER + math.log(8 * math.pi) + math.pi / 2.0 + 2.0 * s


def corr_cos(j, k, u):
    a = math.sqrt(1.0 / L)
    A = np.maximum(-L, -L + u)
    B = np.minimum(L, L + u)
    c = a * a / 2.0
    out = np.zeros_like(u)
    if j + k > 0:
        al = math.pi * (j + k) / L
        be = -math.pi * k * u / L
        out += c * (np.sin(al * B + be) - np.sin(al * A + be)) / al
    else:
        out += c * (B - A)
    if j != k:
        al = math.pi * (j - k) / L
        be = math.pi * k * u / L
        out += c * (np.sin(al * B + be) - np.sin(al * A + be)) / al
    else:
        out += c * (B - A) * np.cos(math.pi * k * u / L)
    return out


def corr_sin(j, k, u):
    a = math.sqrt(1.0 / L)
    A = np.maximum(-L, -L + u)
    B = np.minimum(L, L + u)
    c = a * a / 2.0
    out = np.zeros_like(u)
    if j != k:
        al = math.pi * (j - k) / L
        be = math.pi * k * u / L
        out += c * (np.sin(al * B + be) - np.sin(al * A + be)) / al
    else:
        out += c * (B - A) * np.cos(math.pi * k * u / L)
    if j + k > 0:
        al = math.pi * (j + k) / L
        be = -math.pi * k * u / L
        out -= c * (np.sin(al * B + be) - np.sin(al * A + be)) / al
    return out


def mellin_cos(j, s):
    a = math.sqrt(1.0 / L)
    if j == 0:
        if s == 0:
            return a * 2.0 * L
        return a * (math.exp(s * L) - math.exp(-s * L)) / s
    w = math.pi * j / L
    sp = math.exp(s * L) * (s * math.cos(w * L) + w * math.sin(w * L))
    sm = math.exp(-s * L) * (s * math.cos(w * L) - w * math.sin(w * L))
    return a * (sp - sm) / (s * s + w * w)


def mellin_sin(j, s):
    a = math.sqrt(1.0 / L)
    w = math.pi * j / L
    sp = math.exp(s * L) * (s * math.sin(w * L) - w * math.cos(w * L))
    sm = math.exp(-s * L) * (-s * math.sin(w * L) - w * math.cos(w * L))
    return a * (sp - sm) / (s * s + w * w)


def w_distrib(C_sym, C0):
    val = GAM * C0
    integ = (C_sym - 2.0 * EXP_U * C0) * W_R_KER
    integ[0] = C0 / 2.0
    val += trapz(integ, U)
    for p in PRIMES:
        lp = math.log(p)
        mmax = int(2.0 * L / lp)
        for m in range(1, mmax + 1):
            um = m * lp
            idx = um / du
            i0 = int(idx)
            frac = idx - i0
            if i0 + 1 >= len(U):
                cm = C_sym[-1]
            else:
                cm = C_sym[i0] * (1.0 - frac) + C_sym[i0 + 1] * frac
            val += lp * math.exp(-m * lp / 2.0) * cm
    return val


def build_matrix(N, sector):
    M = np.zeros((N, N))
    for j in range(N):
        for k in range(j, N):
            if sector == "cos":
                C = corr_cos(j, k, U)
                Ck = corr_cos(k, j, U)
            else:
                C = corr_sin(j + 1, k + 1, U)
                Ck = corr_sin(k + 1, j + 1, U)
            C_sym = C + np.flip(Ck)
            v = -w_distrib(C_sym, C[0])
            M[j, k] = v
            M[k, j] = v
    return M


def project(M, Gmat):
    Q, R = np.linalg.qr(np.asarray(Gmat).T, mode="complete")
    V = Q[:, Gmat.shape[0]:]
    return V.T @ M @ V


def analyse(lam, N, NU):
    global L, GAM, PRIMES, U, du, EXP_U, W_R_KER
    L = math.log(lam)
    GAM = EULER + math.log(4.0 * math.pi)
    PRIMES = primes_upto(int(math.floor(math.exp(2 * L))))
    U = np.linspace(0.0, 2.0 * L, NU)
    du = U[1] - U[0]
    EXP_U = np.exp(-U / 2.0)
    with np.errstate(divide="ignore", invalid="ignore"):
        W_R_KER = np.exp(U / 2.0) / (np.exp(U) - np.exp(-U))
    W_R_KER[0] = 0.0

    Cc = c_lambda(lam)
    Mc = build_matrix(N, "cos")
    Ms = build_matrix(N, "sin")
    wc = np.linalg.eigvalsh(Mc)
    ws = np.linalg.eigvalsh(Ms)
    Gc = np.array([[mellin_cos(j, 0.0) for j in range(N)],
                   [mellin_cos(j, 1.0) for j in range(N)]])
    Gs = np.array([[mellin_sin(j + 1, 1.0) for j in range(N)]])
    Pc = project(Mc, Gc)
    Ps = project(Ms, Gs)
    wp = np.linalg.eigvalsh(Pc)
    wq = np.linalg.eigvalsh(Ps)

    gap_p = wp[1] - wp[0] if len(wp) > 1 else float("nan")
    gap_i = wq[1] - wq[0] if len(wq) > 1 else float("nan")
    if NGAPS > 1:
        gaps = [wp[k + 1] - wp[k] for k in range(min(NGAPS, len(wp) - 1))]
        print("  λ=%.0f gaps pair projetés (%d) : %s"
              % (lam, len(gaps), ", ".join("%.4e" % g for g in gaps)))
    if len(LAMBDA_LIST) <= 2 and NGAPS <= 1:
        print("lambda=%.1f  C=%.4f  (e^{2L}=%.1f, premiers=%d, N=%d)"
              % (lam, Cc, math.exp(2 * L), len(PRIMES), N))
        print("  min pair PROJETE = %+.4e ; min impair PROJETE = %+.4e"
              % (wp[0], wq[0]))
        print("  GAP pair PROJETE eps1-eps0 = %+.4e (eps0=%+.4e eps1=%+.4e)"
              % (gap_p, wp[0], wp[1]))
        print("  GAP impair PROJETE eps1-eps0 = %+.4e" % gap_i)
    return gap_p, gap_i


t0 = time.time()
ok_all = True
rows = []
for lam in LAMBDA_LIST:
    if lam <= 1.0:
        print("  SKIP lambda=%.2f (λ≤1 → log λ ≤ 0, hors cadre)" % lam, flush=True)
        continue
    gp, gi = analyse(lam, N_DEF, NU_DEF)
    rows.append((lam, gp, gi))
    ok_all = ok_all and gp >= 0 and gi >= 0
    print("  [%6.1fs]" % (time.time() - t0), flush=True)

print("\n--- TABLE gap spectral (base Hermite N=%d, NU=%d) : " % (N_DEF, NU_DEF)
      + ", ".join("λ=%.0f:%.3f" % (lam, gp) for lam, gp, _ in rows))
xs = [math.log(l) for l, g, _ in rows if math.isfinite(g) and g > 0]
ys = [math.log(g) for l, g, _ in rows if math.isfinite(g) and g > 0]
if len(xs) >= 2:
    import numpy.linalg as _la
    A = np.vstack([xs, np.ones(len(xs))]).T
    pente, logc = _la.lstsq(A, ys, rcond=None)[0]
    beta = -pente
    print("  Régression gap_pair ≈ c·λ^{−β} : pente=%+.4f → β=%+.4f  c≈%.4e  n=%d"
          % (pente, beta, math.exp(logc), len(xs)))
    print("  → %s"
          % ("gap CROÎT avec λ (caveat b.3 numériquement clos)"
             if beta < -0.05
             else "|β|≈0 : gap quasi constant" if abs(beta) < 0.05
             else "β>0 petit : borne polynomiale λ^{−β} plausible" if beta < 10
             else "β>10 : décroissance rapide, attention"))
print("RESULTAT_GLOBAL :", "A+CI >= 0 sur les secteurs (bruit numerique pres)" if ok_all
      else "A+CI a des valeurs propres < 0 (mode constant ou impair)")
print("TERMINE")