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
import numpy as np
import math
import cmath
import sys
import time

LAMBDA = float(sys.argv[1]) if len(sys.argv) > 1 else 13.0
NMAX   = int(sys.argv[2]) if len(sys.argv) > 2 else 60
NU     = int(sys.argv[3]) if len(sys.argv) > 3 else 60000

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

log_t("TERMINE")# ===== C1PROBE : OBL-3' (c1 = <c, phi_1> != 0) + O1 (monotonie phi_0) =====
print("\n[C1PROBE] lambda=%s N=%d L=%.4f" % (LAMBDA, NMAX, L))
a_g = math.sqrt(1.0 / L)
tg = np.linspace(-L, L, 2401)
tpos = tg[tg >= 0.0]
Cv = np.zeros(NMAX)
for j in range(NMAX):
    Cv[j] = trapz(np.cosh(tg / 2.0) * a_g * np.cos(math.pi * j * tg / L), tg)
Gc = np.array([[mellin_cos(j, 0.0) for j in range(NMAX)],
               [mellin_cos(j, 1.0) for j in range(NMAX)]])
Qm, Rm = np.linalg.qr(Gc.T, mode="complete")
Vm = Qm[:, 2:]
Pc = Vm.T @ M_cos[:NMAX, :NMAX] @ Vm
w, v = np.linalg.eigh(Pc)
projC = Vm.T @ Cv
c_k = projC @ v
mu0, mu1, mu2 = w[0], w[1], w[2]

def recon(x, tgrid):
    f = np.zeros_like(tgrid)
    for j in range(NMAX):
        f += x[j] * a_g * np.cos(math.pi * j * tgrid / L)
    return f

phi0 = recon(Vm @ v[:, 0], tpos)         # sur [0, l]
phi1 = recon(Vm @ v[:, 1], tg)           # sur [-l, l]
flips1 = int(np.sum(np.abs(np.diff(np.sign(phi1))) > 0))
# phi0 decroissante en |t| ? (vraie si jamais croissante sur [0,l])
viol = 0
m = 0.0
for val in np.abs(phi0):
    if val > m + 1e-12:
        viol += 1
    m = max(m, val)
minabs_f0 = float(np.min(np.abs(phi0)))
# F+(mu1-) : partie reguliere (poles exclus)
sreg = 0.0
for k in range(2, min(len(w), 80)):
    sreg += c_k[k] ** 2 / (w[k] - mu1)
Fp_reg = 1.0 + 2.0 * (c_k[0] ** 2 / (mu0 - mu1) + sreg)
print("  mu0=%.6e mu1=%.6e mu2=%.6e  gap(mu2-mu1)=%.3e"
      % (mu0, mu1, mu2, mu2 - mu1))
print("  c0=<c,phi0>=%.6e   c1=<c,phi1>=%.6e   |c1/c0|=%.3e"
      % (c_k[0], c_k[1], abs(c_k[1] / c_k[0]) if c_k[0] != 0 else float("nan")))
print("  phi1 flips=%d (2 zeros attendus si nodalite classique)" % flips1)
print("  phi0 sur [0,l]: min|phi0|=%.3e  |phi0| croit %d fois (O1 'decroissante' %s)"
      % (minabs_f0, viol, "REFUTEE" if viol > 0 else "non contredite"))
print("  F+(mu1-) partie reguliere = %.4e (signe du repli quantitatif)"
      % Fp_reg)
print("C1PROBE_TERMINE")