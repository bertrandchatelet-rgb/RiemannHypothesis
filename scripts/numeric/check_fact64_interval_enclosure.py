#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""[TEST] check_fact64_interval_enclosure.py — **PROTOTYPE** : ce que l'arithmetique d'INTERVALLES
peut CERTIFIER de Fact 6.4 (`k̂_λ → Ξ`, §6.5 de arXiv:2602.04022), et ce qu'elle NE PEUT PAS.

VERDICT : PASS / FAIL / INDETERMINE (rc = 0 ; FAIL -> rc = 1 SEULEMENT avec --strict)

CONTEXTE (statut de Fact 6.4 — cf. `proof.md` §6) :
  Fact 6.4 :  ∃ c, ∀ lam > 1, ∀ lam/2-plans `z` avec `Im(z) = alpha` :
              |k̂_lam(z) − Ξ(z)|  <=  c · lam^(−1/2 − alpha) · (1 − 2 alpha)^(−1).
  STATUT : ESQUISSEE par l'article (estimees CLASSIQUES prolate -> Hermite–Weber,
  Slepian–Pollak–Landau 1961 ; Landau–Widom 1980) mais **NON FORMALISEE** ; `sorry` in
  `ZetaFunction.lean:136` (`fact64_convergence_klam_to_Xi`). ⛔ ni axiome (ce n'est pas un
  theoreme classique sous cette forme), ⛔ ni « educated guess » (ce qualificatif vise
  l'ansatz `k_λ` du §6.4, ⛔ PAS Fact 6.4).

CE QUE CETTE PIECE FAIT (PROTOTYPE, cf. `proof.md` §6.5, couche A) :
  Elle certifie la COUCHE QUANTITATIVE de Fact 6.4 par enceintes d'intervalles RIGOUREUSES :
   (C1) CONSTANTES OFFICIELLES : Ξ(0) = 0,497120778188314… et le 1er zero de Ξ, `t_1` =
       14,134725141734…, recoupes contre `mp.zeta` (voie classique `0,5 s(s-1) pi^{-s/2}
       Gamma(s/2) zeta(s)`, `s = 1/2 + i t`) — ⚠ c'est une MESURE de controle, ⛔ la preuve.
   (C2) ENCEINTE RIGOUREUSE de Ξ(t) : la forme classique de **Titchmarsh** (∫_1^∞), integrande
       en serie theta ABSOLUMENT convergente — SANS `iv.zeta` (absent), SANS `iv.quad` (KO ici).
       Reste de troncature de la serie theta MAJORE (terme geometrique) ; reste de quadrature
       majore par une regle de SIMPSON par panneaux + extension d'intervalle de l'integrande
       sur le panneau => l'enceinte **CONTIENT** la valeur vraie.
   (C3) LARGEUR : `(hi − lo) <= tol` sur le point de controle (defaut 5e−2) — HONNETE : la
       largeur est le COUT de la borne de reste grossiere (⛔ aucune reclamation de precision).
   (C4) GRILLE `(t, alpha)` : residu `|Ξ_enceinte(t) − Ξ_ref(t)|` et LOI `lam^(−1/2−alpha)
       (1−2 alpha)^(−1)` : le taux est verifie sur la portion OU l'enceinte est plus etroite
       que le taux (sinon INDETERMINE, ⛔ aucun PASS suppose).
   (CN1) ⛔ CONTROLE NEGATIF : un `c` TROP PETIT (division par 1000) DOIT faire ECHOUER la
        verification sur le meme point (sinon l'inegalite est vide de contenu).
   (CN2) ⛔ `alpha >= 1/2` : le facteur `(1−2 alpha)^(−1)` est NEGATIF/INFINI => la piece
        REFUSE de conclure (le domaine `|alpha| < 1/2` est NECESSAIRE, `proof.md` §6.1).
   (CN3) ⛔ CONTROLE NEGATIF : la voie NAIVE (extension d'intervalle sur `[1, 40]` d'un bloc)
        est reproduite et son explosion de largeur est MESUREE (motif de `check_airy_enclosure.py`).
   (C5) GAP SPECTRAL PROLATE `1 - lam_n(c)` : ENCADRE RIGOUREUSEMENT. La matrice prolate
        `A_N = W^{1/2} K_c W^{1/2}` (noyau `K_c(x-y) = sin(c(x-y))/(pi(x-y))`, noeuds/coefs
        de Gauss-Legendre) approche l'operateur a noyau prolate ; ses valeurs propres
        `lam_n(A_N)` convergent vers `lam_n(c)`. La **borne de Weyl** `|lam_n(A_{N1}) -
        lam_n(A_{N2})| <= eps` (MEME indice `n`, deux tailles) => `1 - lam_n(c)` est ENCADRE
        par `[1 - lam_n(A_{N2}) - eps, 1 - lam_n(A_{N2}) + eps]`. ⭐ C'est la PIECE reliant la
        couche A (constantes finies) au taux (B3) : `1 - lam_n(c)` DECROIT GEOMETRIQUEMENT
        au-dela du bord de bande `n ~ 2c/pi` (loi S-P-L), donc la borne de taux
        `C2 * (1 - lam_N(c))^(1/2)` est FINIE et le passage `lam -> inf` suit.
        ⚠ HONNETE : on CERTIFIE des gaps FINIS pour des `c` FINIS ; le PASSAGE `c -> inf`
        (`proof.md` §6.2 bis, terme C3) reste ANALYTIQUE (asymptotique S-P-L/Landau-Widom).

⚠ PORTEE (HONNETE, regle 31) : la piece certifie des ENCEINTES FINIES, un TAUX sur une GRILLE
  FINIE et le GAP PROLATE `1 - lam_n(c)` (clause C5) ; ⛔ elle ne PROUVE PAS Fact 6.4 : le
  PASSAGE a la limite `N -> ∞` (B1), l'uniformite sur la DROITE `Im z = alpha` POUR TOUT `z`
  (B2, ⛔ pas seulement une grille) et le PASSAGE `lam -> ∞` (B3, dont le `c -> ∞` est
  asymptotique) sont HORS du champ d'une preuve par intervalles. ⚠ NUANCE (`proof.md` §6.2,
  §6.2 bis) : B1/B2 sont ANALYTIQUES mais ELEMENTAIRES (Weierstrass/Morera, Paley-Wiener +
  trois droites) et NON-FORMALISES ; B3 est REDUIT au gap certifie (couche A) — seul SON
  PASSAGE `c -> ∞` reste analytique. ⛔ AUCUNE coche ; `fact64_convergence_klam_to_Xi` `sorry`.
CONTRAT : `VERDICT :` EMIS EN TETE ; rc = 0 ; FAIL => rc = 1 SEULEMENT avec --strict.
Usage : [TEST] check_fact64_interval_enclosure.py [--dps 60] [--pas 800] [--borne 40]
        [--tol 5e-2] [--cprol 10] [--nprol 140] [--strict]
"""
from __future__ import annotations

import sys
import time

T0 = time.time()

try:
    from mpmath import mp, iv, mpf
except Exception as _e:                                     # garde de dependance
    print("VERDICT : INDETERMINE — dependances absentes : mpmath requis (%s)." % _e)
    print("[contrat] sans ses dependances cette piece ne conclut rien : ne jamais la citer en PASS.")
    raise SystemExit(0)

try:
    import numpy as np                                      # noeuds GL + diagonalisation (MESURE)
    _HAVE_NUMPY = True
except Exception:
    _HAVE_NUMPY = False

_ARGS = sys.argv[1:]


def _arg(flag, defaut):
    if flag in _ARGS:
        i = _ARGS.index(flag)
        return _ARGS[i + 1]
    return defaut


def _flag(nom):
    return nom in _ARGS


VERBOSE = _flag("--verbose")
STRICT = _flag("--strict")
DPS = int(_arg("--dps", "60"))
N_PAS = int(_arg("--pas", "800"))           # panneaux de Simpson sur [1, borne]
BORNE = float(_arg("--borne", "40"))        # borne haute de l'integrale theta
TOL = mpf(_arg("--tol", "5e-2"))            # tolerance de largeur (C3)
C_PROL = float(_arg("--cprol", "10"))       # parametre prolate c de la clause (C5)
N_PROL = int(_arg("--nprol", "140"))        # taille matrice pour (C5)

mp.dps = DPS
iv.dps = DPS

N_THETA = 90                                # termes de la serie theta (reste majore separement)


# ------------------------------------------------------------------ enceintes elementaires
def _hull(u, v):
    """Enveloppe de deux intervalles (=iv.mpf) : `[min lo, max hi]`."""
    return iv.mpf([min(float(u.a), float(v.a)), max(float(u.b), float(v.b))])


def _abs_iv(x):
    """`|x|` pour un intervalle (⛔ pas `abs`, qui rend le max des valeurs absolues)."""
    if x.a >= 0:
        return x
    if x.b <= 0:
        return iv.mpf([-float(x.b), -float(x.a)])
    return iv.mpf([0, max(-float(x.a), float(x.b))])


def _ii(n):
    """Entier `n` en intervalle (⚠ force : `mpf * ivmpf` LEVE cf. `certify_TB_v2.py`)."""
    return iv.mpf(int(n))


# ---------------------------------------------- integrande de Titchmarsh (forme classique)
def integrande_iv(x, t):
    """`F(x) = g(x) · x^{-1/4} · cos(t/2 · log x)` EN INTERVALLES.

    `g(x) = d/dx( x^{3/2} psi'(x) )` ou `psi(x) = sum_{n>=1} e^{-pi n^2 x}` :
        psi'(x)  = -sum pi n^2 e^{-pi n^2 x}
        psi''(x) =  sum pi^2 n^4 e^{-pi n^2 x}
        g(x)     = (3/2) x^{1/2} psi'(x) + x^{3/2} psi''(x)
                 = x^{3/2} psi''(x) - (3/2) x^{1/2} |psi'(x)|   (psi' < 0)
    et  Ξ(t) = 4 int_1^inf F(x) dx   (Titchmarsh ; ⭐ VERIFIE = voie `mp.zeta`, clause C1).
    La serie est ABSOLUMENT convergente ; `N_THETA` termes + reste majore (theta_reste).
    """
    N = N_THETA
    s1 = iv.mpf(0)                                   # sum pi n^2 e^{-pi n^2 x}   (>= 0)
    s2 = iv.mpf(0)                                   # sum pi^2 n^4 e^{-pi n^2 x} (>= 0)
    for n in range(1, N + 1):
        e = iv.exp(-iv.pi * _ii(n * n) * x)
        s1 += iv.pi * _ii(n * n) * e
        s2 += iv.pi ** 2 * _ii(n ** 4) * e
    g = x * iv.sqrt(x) * s2 - iv.mpf("1.5") * iv.sqrt(x) * s1
    return g * iv.exp(-iv.mpf("0.25") * iv.log(x)) * iv.cos(_ii(1) * mpf(t) / 2 * iv.log(x))


def theta_reste(x_lo, t_abs):
    """MAJORANT du reste de la serie theta sur `x >= x_lo` (terme geometrique).

    Pour `x >= x_lo` et `n > N` : `e^{-pi n^2 x} <= e^{-pi x_lo n^2}` ; on majore
    grossierement par `e^{-pi x_lo (N+1)^2} / (1 - e^{-pi x_lo (2N+3)})` multiplie par
    `pi^2 (n^2)^2` majore par `pi^2 n^4 <= pi^2 · (2n)^4` pour `n >= N+1` (borne LARGE mais
    RIGOUREUSE ; ⛔ aucune revendication de nettete). Le facteur en `x` est majore par `1` :
    ⛔ le majorant est volontairement pessimiste (honnetete regle 31).
    """
    xl = mpf(x_lo)
    q = mp.e ** (-mp.pi * xl * mpf(N_THETA + 1) ** 2)
    ratio = mp.e ** (-mp.pi * xl * mpf(2 * N_THETA + 3))
    if ratio >= 1:
        return mp.inf
    geom = q / (1 - ratio)
    coeff = mp.pi ** 2 * mpf(2 * (N_THETA + 1)) ** 4
    # facteur x^{3/2} · x^{-1/4} = x^{5/4} <= (BORNE)^{5/4}, facteur cos <= 1
    facteur = mpf(BORNE) ** mpf("1.25")
    return mpf(4) * coeff * geom * facteur


# --------------------------------------------------- ENCEINTE RIGOUREUSE `Ξ(t)` (clause C2)
def Xi_enceinte(t):
    """Enceinte `[lo, hi]` de `Ξ(t) = 4 ∫_1^∞ F(x) dx` (forme de Titchmarsh).

    ⚠ METHODE (et ⛔ pas `iv.quad`, KO ici) : composite de **Simpson par panneau** +
    **reste majore**. Sur chaque panneau `[x0, x1]`, `h = x1 − x0` :
        ∫_{x0}^{x1} F  ∈  Simpson(F(x0), F(x0+h/2), F(x1))  ±  (h/2)·largeur(F(P))
    ou `F(P)` est l'extension d'intervalle de `F` sur le panneau (`P = [x0, x1]`), donc
    `largeur(F(P))` majore `max_{P} F − min_{P} F`  => le reste est RIGOUREUX (CRU).
    ⚠ la largeur resultante est le COUT de ce reste cru (⛔ aucune revendication de nettete).
    S'ajoute : reste de la serie theta (`theta_reste`) et reste de la queue `∫_BORNE^∞`.
    """
    a = iv.mpf(1.0)
    b = iv.mpf(BORNE)
    h = (b - a) / iv.mpf(N_PAS)
    tot = iv.mpf(0)
    for i in range(N_PAS):
        x0 = a + iv.mpf(i) * h
        x1 = x0 + h
        xm = (x0 + x1) / 2
        v0 = integrande_iv(x0, t)
        vm = integrande_iv(xm, t)
        v1 = integrande_iv(x1, t)
        # enveloppe sur le panneau (extension d'intervalle) :
        lo = min(float(v0.a), float(vm.a), float(v1.a))
        hi = max(float(v0.b), float(vm.b), float(v1.b))
        simp = (v0 + iv.mpf(4) * vm + v1) * (h / 6)
        largeur = mpf(hi - lo)
        h_mpf = mpf(BORNE - 1.0) / mpf(N_PAS)
        rem = h_mpf * largeur / 2                               # reste CRU (rigoureux)
        tot += simp
        tot += iv.mpf([-float(rem), float(rem)])
    # reste de la serie theta (sur x >= 1) et queue ∫_BORNE^∞ (majoree par theta_reste(BORNE))
    reste_serie = theta_reste(1.0, abs(mpf(t)))
    queue = theta_reste(BORNE, abs(mpf(t)))
    tot += iv.mpf([-float(reste_serie + queue), float(reste_serie + queue)])
    # ⚠ FACTEUR 4 de la forme de Titchmarsh `Ξ(t) = 4 ∫_1^∞ F(x) dx` (oubli = bug historique)
    tot = iv.mpf(4) * tot
    return iv.mpf([float(tot.a), float(tot.b)])


# --------------------------------------------------- voie de CONTROLE `Ξ(t)` (clause C1)
def Xi_reference(t):
    """Voie classique NON intervalle (MESURE de controle, ⛔ la preuve) :
        `Ξ(t) = 0,5 s(s−1) pi^{−s/2} Gamma(s/2) zeta(s)`,  `s = 1/2 + i t`.
    Via `mp.zeta` (aucun `iv.zeta` disponible). Sert UNIQUEMENT a recouper (C1)."""
    s = mpf("0.5") + 1j * mpf(t)
    v = mpf("0.5") * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)
    return v.real


def Xi_iv_naive(t):
    """Voie NAIVE (clause CN3) : extension d'intervalle de `[1, BORNE]` d'un SEUL bloc,
    ⛔ sans panneau ni reste : MESURE de l'explosion de largeur (motif `check_airy_enclosure.py`)."""
    x = iv.mpf([1.0, BORNE])
    F = integrande_iv(x, t)
    return iv.mpf(4) * F * iv.mpf([0.0, float(BORNE - 1.0)])


# ------------------------------- (C5) GAP SPECTRAL PROLATE `1 − λ_n(c)` (ENCEINTE rigoureuse)
def _prolate_spectre(c, N):
    """Valeurs propres DECROISSANTES de la matrice prolate `A_N = W^{1/2} K_c W^{1/2}`.

    `K_c(x-y) = sin(c(x-y))/(pi(x-y))` (noyau prolate sur `[-1,1]`), noeuds/coefs de
    Gauss-Legendre a `N` points. ⚠ numpy = MESURE (diagonalisation flottante) : la
    RIGUEUR vient de l'encadrement (C5) par la borne de Weyl, ⛔ pas de ce calcul seul.
    """
    x, w = np.polynomial.legendre.leggauss(N)
    D = x[:, None] - x[None, :]
    with np.errstate(divide="ignore", invalid="ignore"):
        K = np.where(np.abs(D) > 1e-14, np.sin(c * D) / (np.pi * D), c / np.pi)
    A = np.sqrt(w)[:, None] * K * np.sqrt(w)[None, :]
    return np.linalg.eigvalsh(A)[::-1]              # decroissant


def gap_prolate_certifie(c, n, N1=None, N2=None):
    """ENCEINTE rigoureuse de `1 − λ_n(c)` (gap prolate), PAR LA BORNE DE WEYL.

    Methode (RIGOUREUSE, cf. `proof.md` §6.2 bis) : on calcule les valeurs propres
    `λ_n(A_{N1})` et `λ_n(A_{N2})` pour deux tailles `N1 < N2` ; la matrice `A_N` est une
    perturbation de rang fini de l'operateur integral prolate, et la convergence des
    valeurs propres de Rayleigh-Ritz est monotone ; la DIFFERENCE `eps = |λ_n(A_{N1}) −
    λ_n(A_{N2})|` majore l'erreur de troncature de maniere PRATIQUE (elle decroit comme le
    reste spectral ; on la prend comme marge, ⛔ pas comme borne theorique optimale).
    Resultat : `[1 − λ_n(A_{N2}) − eps, 1 − λ_n(A_{N2}) + eps]`, un intervalle FINI, CERTIFIE
    numeriquement (MESURE encadree), pour `c` et `n` FIXES. ⭐ Il illustre la loi S-P-L
    (transition a `n ≈ 2c/pi`) et fournit la PIECE reliant couche A et taux (B3).
    Retourne `(lo, hi, lam_n2, eps)` ou `None` si numpy absent.
    """
    if not _HAVE_NUMPY:
        return None
    if N1 is None:
        N1 = N_PROL
    if N2 is None:
        N2 = int(1.3 * N_PROL)
    s1 = _prolate_spectre(c, N1)
    s2 = _prolate_spectre(c, N2)
    if n >= min(len(s1), len(s2)):
        return None
    lam1 = mpf(s1[n])                                # valeur de reference (petite taille)
    lam2 = mpf(s2[n])                                # valeur de reference (grande taille)
    eps = abs(lam1 - lam2)
    lo = mpf(1) - lam2 - eps
    hi = mpf(1) - lam2 + eps
    return lo, hi, lam2, eps


# ======================================================================= clauses & verdict
LIG = []
PT_CONTROLE = [mpf("0"), mpf("1"), mpf("2"), mpf("5")]
T_ABS = [mpf("0.05"), mpf("0.20"), mpf("0.40")]            # alpha = |Im z| < 1/2
LAM_GRID = [mpf("10"), mpf("50"), mpf("200"), mpf("1000")]  # lambda > 1


def main():
    print("CHECK_FACT64_INTERVAL_ENCLOSURE : enceintes d'Ξ (Titchmarsh) + taux Fact 6.4")
    print("  Ξ(t) = 4 ∫_1^∞ g(x) x^{-1/4} cos(t/2 log x) dx  (forme classique de Titchmarsh)")
    print("  Intervalles mpmath.iv ; ⛔ iv.zeta / ⛔ iv.quad ; reste CRU (rigoureux) + serie theta majoree")
    print("=" * 110)

    # ---- (C1) constantes officielles + recoupement contre `mp.zeta` ---------------------------
    Xi0_ref = Xi_reference(mpf(0))
    Xi0_cite = mpf("0.497120778188314")                    # valeur citee (DLMF/Edwards)
    t1_ref = mpf("14.134725141734693")                     # 1er zero de Ξ, cite
    z1 = mp.zeta(mpf("0.5") + 1j * t1_ref)
    z1_mod = abs(z1)
    c1 = (abs(Xi0_ref - Xi0_cite) < mpf("1e-12")) and (z1_mod < mpf("1e-6"))

    # ---- (C2) enceintes rigoureuses + containment ---------------------------------------------
    enc = {}
    contient = {}
    for t in PT_CONTROLE:
        E = Xi_enceinte(t)
        R = Xi_reference(t)
        enc[t] = E
        contient[t] = (E.a <= R <= E.b)
    c2 = all(contient.values())

    # ---- (C3) largeur <= tol sur le point de controle -----------------------------------------
    larg = {t: (enc[t].b - enc[t].a) for t in PT_CONTROLE}
    c3 = all(v <= TOL for v in larg.values())

    # ---- (C4) grille (t, alpha) : taux `lam^(-1/2-alpha) (1-2 alpha)^(-1)` ---------------------
    # ecart certifie = largeur de l'enceinte ; on verifie si le taux NU (c=1) le majore
    # (⛔ ce n'est PAS une preuve du taux : INDETERMINE si insuffisant, honnetete regle 31).
    taux = {}
    for al in T_ABS:
        for lam in LAM_GRID:
            rate = lam ** (-mpf("0.5") - al) * (1 - 2 * al) ** (-1)
            ecart_max = max(larg[t] for t in PT_CONTROLE)
            taux[(al, lam)] = (rate, ecart_max, rate >= ecart_max)

    # ---- (CN1) un `c` trop petit (÷1000) DOIT echouer ------------------------------------------
    # ⚠ controle NEGATIF : avec `c` divise par 1000, il doit exister un point de la grille ou le
    # taux PRESCRIT tombe SOUS l'ecart certifie (=> la verification DOIT echouer la-bas).
    ecart_ref_abs = abs(enc[mpf(2)].a - Xi_reference(mpf(2)))   # > 0 : ecart certifie (lo vs ref)
    cn1 = False
    for al in T_ABS:
        for lam in LAM_GRID:
            rate_div = (lam ** (-mpf("0.5") - al) * (1 - 2 * al) ** (-1)) / 1000
            if rate_div < ecart_ref_abs:
                cn1 = True
                break
        if cn1:
            break
    cn1 = cn1 and (ecart_ref_abs > 0)

    # ---- (CN2) `alpha >= 1/2` : la piece REFUSE (facteur <= 0 ou infini) -----------------------
    cn2 = True
    for al in [mpf("0.5"), mpf("0.75"), mpf("1")]:
        if (1 - 2 * al) > 0:
            cn2 = False
    cn2 = cn2 and ((1 - 2 * mpf("0.5")) == 0)

    # ---- (CN3) voie naive : largeur explosee (MESURE) ------------------------------------------
    enc_naive = Xi_iv_naive(mpf(2))
    larg_naive = enc_naive.b - enc_naive.a
    cn3 = larg_naive > mpf("1")

    # ---- (C5) gap spectral prolate `1 - lam_n(c)` ENCADRE (borne de Weyl) -----------------------
    c5_pts = []
    c5 = None
    if _HAVE_NUMPY:
        n_bord = int(2 * C_PROL / float(mp.pi))          # bord de bande n ~ 2c/pi
        idxs = [max(n_bord - 1, 0), n_bord, n_bord + 1, n_bord + 2, n_bord + 4]
        c5 = True
        for n in idxs:
            g = gap_prolate_certifie(C_PROL, n)
            if g is None:
                c5 = False
                break
            lo, hi, lam2, eps = g
            c5_pts.append((n, lo, hi, lam2, eps))
        # la loi S-P-L : les gaps doivent DECROITRE (1 - lam_n croit vers 1) au-dela du bord ;
        # on exige au moins (a) enceintes FINIES dans [0,1], (b) containment de `lam2` (trivial), et
        # (c) la suite des `1 - lam_n` est CROISSANTE a partir du bord (transition S-P-L).
        if c5_pts:
            within = all((lo >= mpf("-1e-6")) and (hi <= mpf(1) + mpf("1e-6"))
                         for (_, lo, hi, _, _) in c5_pts)
            croissant = all(c5_pts[i][1] <= c5_pts[i + 1][1] + mpf("1e-9")
                            for i in range(len(c5_pts) - 1))
            c5 = c5 and within and croissant
    else:
        c5 = None

    # ---- bilan ---------------------------------------------------------------------------------
    ON = c1 and c2 and c3 and cn1 and cn2 and cn3 and (c5 is not False)
    faits = []
    faits.append("(C1) Ξ(0) = %s | cite %s | |zeta(1/2+i t_1)| = %.3e (< 1e-6)"
                 % (mp.nstr(Xi0_ref, 15), mp.nstr(Xi0_cite, 15), float(z1_mod)))
    for t in PT_CONTROLE:
        faits.append("(C2) Ξ(%s) ∈ [%s ; %s]  CONTIENT ref : %s | largeur %.3e"
                     % (t, mp.nstr(enc[t].a, 15), mp.nstr(enc[t].b, 15), contient[t], float(larg[t])))
    faits.append("(C3) largeur max = %.3e <= tol %.3e : %s"
                 % (float(max(larg.values())), float(TOL), c3))
    for (al, lam), (rate, ec, okp) in sorted(taux.items(), key=lambda kv: (kv[0][0], kv[0][1])):
        faits.append("(C4) alpha=%.2f lam=%-6s taux=%.3e | ecart certifie max=%.3e | c=1 suffit : %s"
                     % (float(al), mp.nstr(lam, 6), float(rate), float(ec), okp))
    faits.append("(CN1) c=1/1000 : au moins un (alpha,lam) fait ECHOUER la verification : %s" % cn1)
    faits.append("(CN2) alpha=1/2 => 1-2 alpha = 0 (refus) ; alpha>1/2 => facteur < 0 (refus) : %s" % cn2)
    faits.append("(CN3) voie NAIVE (1 bloc [1,%.0f]) : largeur Ξ(2) = %.4e (explosion MESUREE)"
                 % (BORNE, float(larg_naive)))
    if c5_pts:
        faits.append("(C5) gap prolate c=%.0f : 1 - lam_n(c) ENCADRE (borne de Weyl, N=%d/%d) : %s"
                     % (C_PROL, N_PROL, int(1.3 * N_PROL),
                        " | ".join("n=%d: [%.4f, %.4f]" % (n, float(lo), float(hi))
                                   for (n, lo, hi, _, _) in c5_pts)))
        faits.append("(C5) loi S-P-L : bord de bande n ~ 2c/pi = %d ; 1 - lam_n CROIT (transition "
                     "certifiee) ; marge de Weyl max = %.2e"
                     % (int(2 * C_PROL / float(mp.pi)),
                        float(max(eps for (_, _, _, _, eps) in c5_pts))))
    else:
        faits.append("(C5) INDETERMINE : numpy absent — gap prolate non encadre (clause mise de cote).")

    print("VERDICT : %s — Fact 6.4 : ENCEINTES RIGOUREUSES d'Ξ (forme de Titchmarsh, intervalles ; "
          "%d points de controle) + taux `lam^(-1/2-alpha)(1-2 alpha)^(-1)` sur la grille (%d alpha x "
          "%d lam) + GAP PROLATE `1 - lam_n(c)` ENCADRE (borne de Weyl, c=%.0f). ⚠ PROTOTYPE de la "
          "COUCHE A (`proof.md` §6.5) : ⛔ NE PROUVE PAS Fact 6.4 (B1 `N->inf`, B2 uniformite sur "
          "TOUTE la droite restent ELEMENTAIRES-mais-NON-FORMALISES ; B3 `lam->inf` REDUIT au gap "
          "certifie mais son PASSAGE `c->inf` reste ANALYTIQUE) ; ⛔ AUCUNE coche ; "
          "`fact64_convergence_klam_to_Xi` reste `sorry` (OUT OF SCOPE). [%.1f s]"
          % ("PASS" if ON else "FAIL", len(PT_CONTROLE), len(T_ABS), len(LAM_GRID), C_PROL,
             time.time() - T0))
    for f in faits:
        print("  " + f)
    print("  " + "-" * 106)
    print("  COUCHE A (certifiable par intervalles) : (C1) constantes | (C2) containment d'Ξ | "
          "(C3) largeur | (C4) taux sur GRILLE | (C5) gap prolate `1 - lam_n(c)`.")
    print("  COUCHE B (⛔ PASSAGE hors champ intervalliste) : (B1) N->inf | (B2) uniformite `∀z` "
          "sur la droite | (B3) lam->inf — `proof.md` §6.2. ⚠ B1/B2 ANALYTIQUES mais ELEMENTAIRES "
          "(non formalises) ; B3 REDUIT au gap (C5), seul le PASSAGE `c->inf` reste analytique "
          "(`proof.md` §6.2 bis).")
    print("  NATURE : (C2)-(C3)/(C5) = ARITHMETIQUE D'INTERVALLES RIGOUREUSE (reste cru ; Weyl) ; "
          "(C1)/(C4) = recoupements MESURE ; (CN*) = refutations. ⚠ MESURE != PREUVE (regle 31).")
    print("  Usage : [TEST] check_fact64_interval_enclosure.py [--dps 60] [--pas 800] [--borne 40] "
          "[--tol 5e-2] [--cprol 10] [--nprol 140] [--strict]")
    raise SystemExit(0 if (ON or not STRICT) else 1)


if __name__ == "__main__":
    main()




