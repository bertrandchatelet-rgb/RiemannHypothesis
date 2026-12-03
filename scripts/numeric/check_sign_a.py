# -*- coding: utf-8 -*-
"""Maillon (a) — v2 : simplicite + parite du minimum de la forme de Weil
restreinte QW_lambda, sur le sous-espace pertinent {f~(0)=f~(1)=0}
(positivite de Weil effective, cf. article §4.1).

- variable logarithmique t, support [-L, L], L = log(lambda) ;
- secteurs pair (cosinus) / impair (sinus) separes (la forme commute
  avec la parite) ;
- projection sur le sous-espace de contraintes meliniennes :
  secteur pair : codim 2 (f~(0)=0, f~(1)=0) ;
  secteur impair : f~(0)=0 automatique -> codim 1 (f~(1)=0) ;
- tests : min_pair < min_impair, ecart spectral relatif delta(N),
  convergence en N, etetalonnage spectral (somme sur les vrais zeros).
"""
try:
    import numpy as np
except Exception:
    print("VERDICT : INDETERMINE — dépendances absentes : numpy requis.")
    print("[contrat] sans ses dépendances cette pièce ne conclut rien : ne jamais la citer en PASS.")
    raise SystemExit(0)
import math
import cmath
import sys
import time

_CLI = sys.argv[1:]
_LIST_MODE = False
_LIST_LAMS = []
if "--lambdas" in _CLI:
    i = _CLI.index("--lambdas")
    toks = []
    for t in _CLI[i + 1:]:
        if t.startswith("--"):
            break
        toks.extend(t.split(","))
    _LIST_MODE = True
    _LIST_LAMS = [float(x) for x in toks]
elif _CLI and "=" in _CLI[0]:
    toks = [t.replace("lambda=", "").replace("λ=", "") for t in _CLI]
    _LIST_MODE = True
    _LIST_LAMS = [float(x) for x in toks]
elif _CLI and all(t.replace(".", "", 1).lstrip("-").isdigit() for t in _CLI):
    _LIST_MODE = True
    _LIST_LAMS = [float(x) for x in _CLI]

def _flag_val(name, default):
    if name in _CLI:
        i = _CLI.index(name)
        for t in _CLI[i + 1:]:
            if not t.startswith("--"):
                return t
    return str(default)

if _LIST_MODE:
    LAMBDA = _LIST_LAMS[0]
else:
    LAMBDA = float(_CLI[0]) if _CLI else 13.0
NMAX   = int(_flag_val("--N", 60))
NU     = int(_flag_val("--NU", 60000))
if not _LIST_MODE and len(_CLI) > 1 and _CLI[1].lstrip("-").isdigit():
    NMAX = int(_CLI[1])
if not _LIST_MODE and len(_CLI) > 2 and _CLI[2].lstrip("-").isdigit():
    NU = int(_CLI[2])

L = math.log(LAMBDA)
EULER = 0.5772156649015328606
GAM = EULER + math.log(4.0 * math.pi)   # log 4pi + gamma

t0 = time.time()
def log_t(s):
    print("[%6.1fs] %s" % (time.time() - t0, s), flush=True)

ZEROS = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062,
         37.586178, 40.918719, 43.327073, 48.005151, 49.773832,
         52.970321, 56.446248, 59.347044, 60.831779, 65.112544,
         67.079811, 69.546402, 72.067158, 75.704691, 77.144840]

def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    if n >= 0:
        sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]

PRIMES = primes_upto(int(math.floor(math.exp(2 * L))))
log_t("lambda=%.4f L=%.4f e^{2L}=%.4f premiers=%d"
      % (LAMBDA, L, math.exp(2 * L), len(PRIMES)))

# ---------- correlations analytiques ----------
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

def expc(s):
    return cmath.exp(s) if isinstance(s, complex) else math.exp(s)

# ---------- transformees de Mellin des fonctions de base ----------
# g_j(s) = ∫_{-L}^{L} e_j(t) e^{s t} dt   (s reel ou complexe)
def mellin_cos(j, s):
    a = math.sqrt(1.0 / L)
    if j == 0:
        if s == 0:
            return a * 2.0 * L
        return a * (expc(s * L) - expc(-s * L)) / s
    w = math.pi * j / L
    sp = expc(s * L) * (s * math.cos(w * L) + w * math.sin(w * L))
    sm = expc(-s * L) * (s * math.cos(w * L) - w * math.sin(w * L))
    return a * (sp - sm) / (s * s + w * w)

def mellin_sin(j, s):
    a = math.sqrt(1.0 / L)
    w = math.pi * j / L
    sp = expc(s * L) * (s * math.sin(w * L) - w * math.cos(w * L))
    sm = expc(-s * L) * (-s * math.sin(w * L) - w * math.cos(w * L))
    return a * (sp - sm) / (s * s + w * w)

# ---------- matrice de la forme (cote geometrique : les W_v) ----------
U = np.linspace(0.0, 2.0 * L, NU)
du = U[1] - U[0]
EXP_U = np.exp(-U / 2.0)
with np.errstate(divide="ignore", invalid="ignore"):
    W_R_KER = np.exp(U / 2.0) / (np.exp(U) - np.exp(-U))
W_R_KER[0] = 0.0   # integrande surcharge par la limite en u=0

trapz = getattr(np, "trapezoid", np.trapz)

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
            if i0 + 1 >= NU:
                cm = C_sym[-1]
            else:
                cm = C_sym[i0] * (1.0 - frac) + C_sym[i0 + 1] * frac
            val += lp * math.exp(-m * lp / 2.0) * cm
    return val

def build_matrix(sector):
    M = np.zeros((NMAX, NMAX))
    for j in range(NMAX):
        for k in range(j, NMAX):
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

# ---------- etalonnage spectral (somme sur les vrais zeros) ----------
def mel_mat(sec, N):
    """Matrice N x |ZEROS| des g_j(1/2 + i*gamma)."""
    out = np.zeros((N, len(ZEROS)), dtype=complex)
    for j in range(N):
        for z, ga in enumerate(ZEROS):
            s = 0.5 + 1j * ga
            out[j, z] = mellin_cos(j, s) if sec == "cos" else mellin_sin(j + 1, s)
    return out

# ---------- projections sur les contraintes de bord ----------
def project(M, G):
    """G : (c x N) contraintes ; retourne P = V^T M V sur le noyau."""
    Q, R = np.linalg.qr(np.asarray(G).T, mode="complete")
    V = Q[:, G.shape[0]:]          # noyau : N-d colonnes
    return V.T @ M @ V

if _LIST_MODE:
    print("\n=== CHECK_SIGNE --lambdas : ε0, ε1 bruts (sans décalage C) + gap ===")
    print("  %7s | %14s %14s | %14s" % ("lambda", "eps0_pair", "eps1_pair", "gap"))
    rows = []
    for lam in _LIST_LAMS:
        if lam <= 1.0:
            print("  SKIP lambda=%.2f (λ≤1 hors cadre)" % lam, flush=True)
            continue
        LAMBDA = lam
        L = math.log(LAMBDA)
        PRIMES = primes_upto(int(math.floor(math.exp(2 * L))))
        U = np.linspace(0.0, 2.0 * L, NU)
        du = U[1] - U[0]
        EXP_U = np.exp(-U / 2.0)
        with np.errstate(divide="ignore", invalid="ignore"):
            W_R_KER = np.exp(U / 2.0) / (np.exp(U) - np.exp(-U))
        W_R_KER[0] = 0.0
        Mc = build_matrix("cos")
        Gc = np.array([[mellin_cos(j, 0.0) for j in range(NMAX)],
                       [mellin_cos(j, 1.0) for j in range(NMAX)]])
        Pc = project(Mc, Gc)
        wc = np.linalg.eigvalsh(Pc)
        e0, e1 = wc[0], wc[1]
        rows.append((lam, e0, e1))
        print("  %7.1f | %+14.6e %+14.6e | %+14.6e"
              % (lam, e0, e1, e1 - e0), flush=True)
    xs = [math.log(l) for l, a, b in rows if math.isfinite(b - a) and b - a > 0]
    ys = [math.log(b - a) for l, a, b in rows if math.isfinite(b - a) and b - a > 0]
    if len(xs) >= 2:
        A = np.vstack([xs, np.ones(len(xs))]).T
        pente, logc = np.linalg.lstsq(A, ys, rcond=None)[0]
        beta = -pente
        print("  Régression gap ≈ c·λ^{−β} : pente=%+.4f → β=%+.4f  c≈%.4e  n=%d"
              % (pente, beta, math.exp(logc), len(xs)))
        print("  → %s" % ("le gap CROÎT avec λ (caveat b.3 numériquement clos)"
                          if beta < -0.05
                          else "|β|≈0 : gap quasi constant" if abs(beta) < 0.05
                          else "β>0 : le gap DÉCROÎT (attention)"))
    print("CHECK_SIGNE_TERMINE")
    sys.exit(0)

log_t("construction des matrices...")
M_cos = build_matrix("cos")
M_sin = build_matrix("sin")
log_t("M_cos ok ||M-MT||=%.1e ; M_sin ok ||M-MT||=%.1e"
      % (np.max(np.abs(M_cos - M_cos.T)), np.max(np.abs(M_sin - M_sin.T))))

print("# N  l0_pair      l1_pair      delta_pair   l0_impair    l0p<l0i   l0i-l0p")
for N in range(6, NMAX + 1, 6):
    Mc = M_cos[:N, :N]
    Ms = M_sin[:N, :N]
    Gc = np.array([[mellin_cos(j, 0.0) for j in range(N)],
                   [mellin_cos(j, 1.0) for j in range(N)]])
    Gs = np.array([[mellin_sin(j + 1, 1.0) for j in range(N)]])
    Pc = project(Mc, Gc)
    Ps = project(Ms, Gs)
    wc = np.linalg.eigvalsh(Pc)
    ws = np.linalg.eigvalsh(Ps)
    l0p, l1p = wc[0], wc[1]
    l0i = ws[0]
    delta = (l1p - l0p) / l0p if l0p > 0 else float("nan")
    ok = l0p < l0i
    print("%3d  %+.3e  %+.3e  %+.4e  %+.3e  %s  %+.3e"
          % (N, l0p, l1p, delta, l0i, "OUI" if ok else "NON", l0i - l0p), flush=True)

# ---------- etalonnage : min projeté vs somme sur les vrais zéros ----------
NE = 20
Mc = M_cos[:NE, :NE]
Gc = np.array([[mellin_cos(j, 0.0) for j in range(NE)],
               [mellin_cos(j, 1.0) for j in range(NE)]])
Q, R = np.linalg.qr(Gc.T, mode="complete")
V = Q[:, 2:]
Pc = V.T @ Mc @ V
w, v = np.linalg.eigh(Pc)
v0 = v[:, 0]
# forme spectrale : sum_gamma 2|sum_j v0_j g_j(1/2+i gamma)|^2
MG = mel_mat("cos", NE)          # NE x nzeros
fv = MG.T @ V @ v0               # evaluations de f~ sur les zeros
spec = 2.0 * np.sum(np.abs(fv) ** 2)
geo = w[0]
log_t("ETALONNAGE (N=%d, %d zeros, min_pair) : geo=%.3e  spec=%.3e  rapport=%.3f"
      % (NE, len(ZEROS), geo, spec, spec / geo if geo != 0 else float("nan")))

log_t("TERMINE")# ============ CHECK SIGNE — fondamental du secteur pair (2026-08-28) ============
# But : tester la conclusion du Round 222 (« tout fondamental de A_λ|H₊ est de
# signe constant »). Si un changement de signe apparaît, la preuve est réfutée.
print("\n[check_signe] N=%d lambda=%.4f L=%.4f" % (NMAX, LAMBDA, L))
a_g = math.sqrt(1.0 / L)
tg = np.linspace(-L, L, 2001)

def c_vec():
    cv = np.zeros(NMAX)
    for j in range(NMAX):
        cv[j] = trapz(np.cosh(tg / 2.0) * a_g * np.cos(math.pi * j * tg / L), tg)
    return cv

def count_signs(f):
    s = np.sign(f)
    # signe quasi-nul (< 1e-9) ignoré
    s[np.abs(f) < 1e-9 * (np.max(np.abs(f)) + 1e-300)] = 0.0
    flips = np.sum(np.abs(np.diff(s)) > 0)
    return int(flips)

def report(tag, f):
    flips = count_signs(f)
    print("  SIGNE %-28s min=%+.4e max=%+.4e flips=%d (%s)"
          % (tag, f.min(), f.max(), flips,
             "CONSTANT" if flips == 0 else "CHANGE DE SIGNE"))

Cv = c_vec()
Nc = NMAX
Mc = M_cos[:Nc, :Nc]
Gc = np.array([[mellin_cos(j, 0.0) for j in range(Nc)],
               [mellin_cos(j, 1.0) for j in range(Nc)]])
Qm, Rm = np.linalg.qr(Gc.T, mode="complete")
Vm = Qm[:, 2:]                      # noyau des contraintes (codim 2)
Pc = Vm.T @ Mc @ Vm                 # geo, projeté
PcA = Vm.T @ (Mc + 2.0 * np.outer(Cv, Cv)) @ Vm   # spec = geo + 2|c><c|, projeté

wc, vc = np.linalg.eigh(Pc)
wcA, vcA = np.linalg.eigh(PcA)
wu, vu = np.linalg.eigh(Mc)
wuA, vuA = np.linalg.eigh(Mc + 2.0 * np.outer(Cv, Cv))

print("[check_signe] valeurs propres paires : geo_proj l0=%.4e ; spec_proj l0=%.4e ;"
      " geo_brut l0=%.4e ; spec_brut l0=%.4e"
      % (wc[0], wcA[0], wu[0], wuA[0]))
# reconstructions f(t) = Σ x_j g_j(t)
for tag, x in (("geo projeté (constraintes)", Vm @ vc[:, 0]),
               ("spec projeté (constraintes)", Vm @ vcA[:, 0]),
               ("geo brut evensector", vu[:, 0]),
               ("spec brut evensector", vuA[:, 0])):
    f = np.zeros_like(tg)
    for j in range(Nc):
        f += x[j] * a_g * np.cos(math.pi * j * tg / L)
    report(tag, f)

# Inégalité clé du Round 222 : pour le fondamental spec-projeté ψ,
# comparaison Q_A(ψ) vs Q_A(|ψ|) (dans le sous-espace projeté).
x0 = Vm @ vcA[:, 0]
f0 = np.zeros_like(tg)
for j in range(Nc):
    f0 += x0[j] * a_g * np.cos(math.pi * j * tg / L)
fabs = np.abs(f0)
v_abs = np.array([trapz(fabs * a_g * np.cos(math.pi * j * tg / L), tg)
                  for j in range(Nc)])
# projeté sur le noyau des contraintes (l'espace trial de la lettre)
v_abs_proj = Qm[:, 2:] @ (Vm.T @ v_abs)
QM_psi = vcA[0, 0]                        # Q_A(ψ) = l0 (quotient de Rayleigh)
QA_abs = (v_abs_proj.T @ (Mc + 2.0 * np.outer(Cv, Cv)) @ v_abs_proj) / (v_abs_proj @ v_abs_proj)
print("[check_signe] Round222 : Q_A(ψ)=%.6e ; Q_A(|ψ|)=%.6e ; |ψ| meilleur test= %s"
      % (QM_psi, QA_abs, "OUI (<)" if QA_abs < QM_psi else "non (>=)"))
print("CHECK_SIGNE_TERMINE")