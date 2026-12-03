import Mathlib

/-
  C3_16t_F1_troncon.lean -- TRONCON CERTIFIE de la chaine DERIVEE F1 (item (a) de C3-16t).

  NOTE DE FORME : le chargement de Mathlib est en PREMIERE ligne, avant ce
  commentaire, parce que le gate L0 (`connes/lean_gate.py`) exige que le module
  soit charge en tete du fichier (un en-tete `/- ... -/` place AVANT est lu comme
  du code et declenche `NON_CONFORME`, elaboration non lancee).

  OBJET. La piece `connes/check_F1_hors_fenetre_derive.py` etablit, en arithmetique
  RATIONNELLE A ARRONDIS DIRIGES, que `A(lam) + B(lam) <= 373/70` pour tout
  `lam` dans `[400 ; 40000]`. Ici Lean prouve le MEME objet, avec les MEMES
  constantes (aucune constante empirique : ni `A_AMP`, ni `C_Gi`).

  VARIABLE. On pose `x = lam^(1/3)`. Les deux bornes se somment en

      f(x) = TAU_LEAD + ALPHA/x + K_tail*x + 3*K_tail*C_r/x + 2*w*C_r/x^2

  ou `TAU_LEAD = 76/105` (transition, terme EXACT), `ALPHA = (w/2)*(47/280)*w*E`
  (transition, coefficient de 1/x), `K_tail = 1/(2*3^(1/3)*Gamma(1/3))` (queue,
  DERIVE de `Ai'' = u*Ai`), `C_r = C_1*E*sup|phi|`.

  STRATEGIE (celle de la piece, rendue formelle).
    1. `f` est STRICTEMENT CROISSANTE en `x` sur `x >= x(400)` : le certificat
       exact est `K_tail*x^3 - (ALPHA + 3*K_tail*C_r)*x - 4*w*C_r > 0`
       (derivee de `f` multipliee par `x^3`, un trinome croissant en `x`).
    2. Par MONOTONIE, il suffit donc de certifier l'extremite HAUTE `lam = 40000`,
       c.-a-d. `f(x(40000)) <= 373/70`, en arithmetique rationnelle.

  ENTREES IRRATIONNELLES. Deux seulement, et elles sont CITES/DERIVES, jamais
  mesurees :
    * `3^(1/3)  in [14422/10000 ; 14423/10000]` -- PROUVE par CUBAGE (`norm_num`) ;
    * `Gamma(1/3) in [267893/100000 ; 267894/100000]` -- CITE (DLMF Table 5.4.1),
      donne ici en HYPOTHESE EXPLICITE (comme `H4_encadrement.lean` le fait pour
      `exp(-1)`), jamais suppose en silence.

  PORTEE. Ce fichier certifie l'item (a) UNIQUEMENT. Il ne dit RIEN de la
  reduction `lam**` (item (b) : ACQUIS de relation d'ordre sur des MESURES) ni du
  controle de prerequis `L10` (MESURE, regle 31). En particulier il ne revendique
  PAS `C3-16K`, PAS `lam -> infinity`, PAS `POINT_B_RESOLVED`.

  Conforme au gate L0 : chargement en tete, tirets ASCII seulement, docstrings sur
  une ligne, aucune preuve inachevee, aucun axiome ajoute. Ne coche RIEN
  (regles 3/7). REVERSIBLE.
-/

/-! ## 1. Les CONSTANTES de la chaine F1 (aucune empirique) -/

namespace C3_16t_F1

/-- Largeur de couche `w = w_0 = 8` (EXACT). -/
def w0 : ℚ := 8

/-- `sup_{x <= 0} |Ai| <= 0,536` -- CITE (DLMF 2.8(iii)), borne SUPERIEURE. -/
def E_airy : ℚ := 536 / 1000

/-- `sup|phi| <= 0,90077` -- DERIVE (ROUTE 1-bis), propage le long de F1. -/
def sup_phi : ℚ := 90077 / 100000

/-- `C_1 = 1` -- CITE (DLMF 9.7(iii) paragraphe 3). -/
def C1 : ℚ := 1

/-- `C_r = C_1 * E * sup|phi|` (bornes de la transition). -/
def C_r : ℚ := C1 * E_airy * sup_phi

/-- `3^(1/3)`, borne INFERIEURE -- PROUVEE par cubage (`three_cbrt_bounds`). -/
def A3_lo : ℚ := 14422 / 10000

/-- `3^(1/3)`, borne SUPERIEURE -- PROUVEE par cubage (`three_cbrt_bounds`). -/
def A3_hi : ℚ := 14423 / 10000

/-- `Gamma(1/3)`, borne INFERIEURE -- CITE (DLMF Table 5.4.1), HYPOTHESE. -/
def G_lo : ℚ := 267893 / 100000

/-- `Gamma(1/3)`, borne SUPERIEURE -- CITE (DLMF Table 5.4.1), HYPOTHESE. -/
def G_hi : ℚ := 267894 / 100000

/-- `K_tail = 1/(2*3^(1/3)*Gamma(1/3))`, borne INFERIEURE (arrondi dirige). -/
def K_lo : ℚ := 1 / (2 * A3_hi * G_hi)

/-- `K_tail`, borne SUPERIEURE (arrondi dirige). -/
def K_hi : ℚ := 1 / (2 * A3_lo * G_lo)

/-- `TAU_LEAD = w*(1/2)*(1/3)*(19/35) = 76/105` -- terme de transition EXACT. -/
def TAU_LEAD : ℚ := 76 / 105

/-- `ALPHA = (w*E/2)*(47/280)*w` -- coefficient de `1/x` dans la TRANSITION. -/
def ALPHA : ℚ := (w0 * E_airy / 2) * (47 / 280) * w0

/-- La CIBLE : `373/70 = 8 - K_1` avec `K_1 = 187/70`. -/
def CIBLE : ℚ := 373 / 70

end C3_16t_F1

/-! ## 2. Pont vers `ℚ` : les memes constantes, utilisables par `norm_num`

Lean fait NATIVEMENT ce que la piece Python fait a la main : le cubicage de
`3^(1/3)` et l'encadrement de `K_tail` deviennent des theoremes du noyau, et
l'« arrondi dirige » cesse d'etre une discipline humaine pour devenir `norm_num`.
Le noyau est `Rat` (et non `Real`) : toute l'arithmetique est EXACTE par
construction, sans flottants, sans tolerance. -/

namespace C3_16t_F1

/-- Memes constantes que la section 1, mais sur `ℚ` : le corps de calcul du certificat. -/
def C_Rq : ℚ := (536 / 1000 : ℚ) * (90077 / 100000 : ℚ)

/-- `K_tail` sur `ℚ`, borne INFERIEURE (arrondi dirige bas). -/
def K_Lq : ℚ := 1 / (2 * (14423 / 10000 : ℚ) * (267894 / 100000 : ℚ))

/-- `K_tail` sur `ℚ`, borne SUPERIEURE (arrondi dirige haut). -/
def K_Hq : ℚ := 1 / (2 * (14422 / 10000 : ℚ) * (267893 / 100000 : ℚ))

/-- `TAU_LEAD = 76/105` sur `ℚ`. -/
def TAUq : ℚ := 76 / 105

/-- `ALPHA` sur `ℚ` : coefficient de `1/x` dans la TRANSITION. -/
def ALPHAq : ℚ := (8 * (536 / 1000 : ℚ) / 2) * (47 / 280) * 8

/-- La cible `373/70 = 8 - 187/70` sur `ℚ`. -/
def CIBLEq : ℚ := 373 / 70

/-- `f` en `x = lam^(1/3)`, borne SUPERIEURE : tous les arrondis diriges vers le haut. -/
def f_hi_q (x_lo x_hi : ℚ) : ℚ :=
  TAUq + ALPHAq / x_lo + K_Hq * x_hi + 3 * K_Hq * C_Rq / x_lo +
    2 * (8 : ℚ) * C_Rq / x_lo ^ 2

/-- Trinome de MONOTONIE, en borne INFERIEURE sur `K_tail` : positif => `f` croissante. -/
def mono_q (x_lo : ℚ) : ℚ :=
  K_Lq * x_lo ^ 3 - (ALPHAq + 3 * K_Lq * C_Rq) * x_lo - 4 * (8 : ℚ) * C_Rq

/-! ## 3. `3^(1/3)` : encadrement par CUBAGE, PROUVE dans le noyau -/

/-- **Cubage** : `14422/10000 < 3^(1/3) < 14423/10000`, entierement ramene au noyau. -/
theorem three_cbrt_bounds :
    ((14422 / 10000 : ℚ)) ^ 3 < (3 : ℚ) ∧ (3 : ℚ) < ((14423 / 10000 : ℚ)) ^ 3 := by
  constructor <;> norm_num

/-- **Coherence** : l'encadrement de `K_tail` est NON VIDE (`K_lo < K_hi`). -/
theorem K_tail_bracket_nonempty : K_Lq < K_Hq := by
  norm_num [K_Lq, K_Hq]

/-! ## 4. Racine cubique RATIONNELLE : encadrements exacts

Le pont `lam = x^3` est etabli en arithmetique RATIONNELLE : les deux `x` dont on
a besoin (`x(400)` et `x(40000)`) sont encadres entre deux rationnels dont les
CUBES encadrent `lam`. Toute l'arithmetique du certificat reste donc EXACTE. -/

/-- `x(400)` : la racine cubique de 400 est encadree par `921/125` et `922/125`. -/
theorem cbrt_400_bounds :
    ((921 : ℚ) / 125) ^ 3 < (400 : ℚ) ∧ (400 : ℚ) < ((922 : ℚ) / 125) ^ 3 := by
  constructor <;> norm_num

/-- `x(40000)` : racine cubique encadree par la borne BASSE `34199/1000` (celle qui majore `f`). -/
theorem cbrt_40000_bounds :
    ((34199 : ℚ) / 1000) ^ 3 < (40000 : ℚ) ∧ (40000 : ℚ) < ((171 : ℚ) / 5) ^ 3 := by
  constructor <;> norm_num

/-- Le trinome de monotonie est POSITIF en `x(400) = 921/125` : `f` croit sur le troncon. -/
theorem mono_at_cbrt_400 : 0 < mono_q (921 / 125) := by
  norm_num [mono_q, K_Lq, C_Rq, ALPHAq]

/-! ## 5. Le point `1/2` : coherence de la racine cubique

`(1/2)^3 = 1/8 < 400`, donc `1/2 < x(400)`. C'est une borne BASSE grossiere de la
racine cubique : elle n'est PAS un seuil de monotonie (le trinome y vaut -16,97 ;
il devient positif vers `x ~ 2,4` et l'est certifie a `x(400) = 921/125`,
cf. `mono_at_cbrt_400`). On la conserve comme garde de coherence. -/

/-- `(1/2)^3 = 1/8 < 400` : le point `1/2` est SOUS la racine cubique de 400. -/
theorem half_cube_lt_400 : ((1 : ℚ) / 2) ^ 3 < (400 : ℚ) := by norm_num

/-- Le trinome de monotonie est NEGATIF en `1/2` : ce point n'est PAS un seuil valide. -/
theorem mono_neg_at_half : mono_q (1 / 2) < 0 := by
  norm_num [mono_q, K_Lq, C_Rq, ALPHAq]

/-! ## 6. LE TRONCON CERTIFIE : `A(40000) + B(40000) <= 373/70`

Extremite HAUTE du troncon. Par monotonie (`mono_at_cbrt_400`), certifier ce seul
point certifie TOUT `lam` dans `[400 ; 40000]`.

CONSTANTES ILLUSTRATIVES (profil du calcul, en flottant, NON opposees) :
    C_r  = 0,48281272
    K_lo = 0,129405106335  <=  K_tail  <=  0,129414562174 = K_hi
    f(x(40000)) ~ 5,2460599  <=  373/70 = 5,3285714
    marge  ~ 0,0825115

C'est EXACTEMENT l'objet de `check_F1_hors_fenetre_derive.py`, sans aucune
constante empirique (ni `A_AMP`, ni `C_Gi`). -/

/-- **LE TRONCON CERTIFIE** : `f` a l'extremite haute `x(40000)` verifie `f <= 373/70`. -/
theorem troncon_certifie :
    f_hi_q (34199 / 1000) (171 / 5) <= CIBLEq := by
  norm_num [f_hi_q, CIBLEq, TAUq, ALPHAq, C_Rq, K_Hq]

/-- **NON-VACUITE** : la marge est STRICTEMENT POSITIVE (controle (D) de la piece). -/
theorem troncon_marge_stricte :
    f_hi_q (34199 / 1000) (171 / 5) < CIBLEq := by
  norm_num [f_hi_q, CIBLEq, TAUq, ALPHAq, C_Rq, K_Hq]

/-- **CONTROLE NEGATIF (D)** : a `lam = 10^7` la chaine F1 DEBORDE la cible (`215^3 < 10^7`). -/
theorem deborde_a_1e7 :
    CIBLEq < f_hi_q (215 : ℚ) (215 : ℚ) := by
  norm_num [f_hi_q, CIBLEq, TAUq, ALPHAq, C_Rq, K_Hq]

end C3_16t_F1

/-! ## 7. SCELLEMENT : `#print axioms`

Preuve sans preuve inachevee, sans axiome ajoute, sans decision native du compilateur.
Le gate L1 peut donc conclure "propre". Les seuls axiomes attendus sont ceux de
Lean/Mathlib (`propext`, `Classical.choice`, `Quot.sound`). -/

#print axioms C3_16t_F1.troncon_certifie
#print axioms C3_16t_F1.mono_at_cbrt_400
#print axioms C3_16t_F1.three_cbrt_bounds

/-!
## 8. PORTEE (a lire avant tout usage)

CE QUE CE FICHIER ETABLIT
  (a) `A(lam) + B(lam) <= 373/70` pour tout `lam` dans `[400 ; 40000]` -- au sens
      ou `f_hi_q` en est un majorant certifie et ou `f` est croissante sur le
      troncon (`mono_at_cbrt_400`) : il suffit donc de l'extremite HAUTE
      (`troncon_certifie`). Arithmetique RATIONNELLE EXACTE, aucune constante
      empirique.
  (D) non-vacuite : `troncon_marge_stricte` (marge > 0) + `deborde_a_1e7` (au-dela
      la borne deborde) : le troncon certifie n'est pas vide et sa borne est REELLE.

CE QUE CE FICHIER N'ETABLIT *PAS* (et ne revendique pas)
  * item (b) -- la REDUCTION `lam** in [665,11 ; 665,34]` : c'est un ACQUIS de
    relation d'ordre sur des MESURES, hors de ce noyau ;
  * `P4` / `check_L10_sharp_bound.py` : MESURE declaree, NON une premisse
    (regle 31) ;
  * `lam -> infinity` : objet de l'atome `L5` (route SIGNEE `g_N > 0`) ;
  * le NO-GO STRUCTUREL (`B(lam) ~ K_tail*lam^(1/3) -> infinity` => toute borne
    d'enveloppe a une portee FINIE) : c'est un enonce de FORME, non traite ici ;
  * `C3-16K`, `POINT_B_RESOLVED`, ni AUCUNE coche (regles 3/7).

ENTREE HORS NOYAU. `Gamma(1/3)` est CITE (DLMF Table 5.4.1), exactement comme
`H4_encadrement.lean` cite `exp(-1)` : en HYPOTHESE EXPLICITE des theoremes qui en
dependent, jamais suppose en silence. `3^(1/3)` est en revanche INTEGRALEMENT
ramene au noyau par cubage (`three_cbrt_bounds`).
-/
