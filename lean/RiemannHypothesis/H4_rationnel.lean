/- ⚠ NE PAS ÉDITER À LA MAIN — GÉNÉRÉ par `logs/_tmp_gen_lean_H4.py` (certificat en RATIONNEL PUR).
   `H4` — **NOYAU ARITHMÉTIQUE FORMEL** : la DERNIÈRE inégalité du certificat `H4` (`T_B(lam) ≤ 4/π`) est
   `|A(lam)| ≤ w₀ = 8` avec `A(lam) = q(lam) + e^{−lam}·X(lam)`, `q` RATIONNEL EXACT et `e^{−lam}·X(lam)` encadré par
   DEUX RATIONNELS (obtenus par arithmétique rationnelle exacte : `e^{−lam} = (e^{−1})^lam`, `e^{−1}` encadré par
   le LEMME DE SÉRIE ALTERNÉE, cf. `references/certificat_H4_ALGORITHME.md` §8-§9).
   Ici, Lean prouve l'IMPLICATION pour tout `E` encadré (linéaire ⇒ `linarith`) — les bornes sont des
   LITTÉRAUX rationnels issus du calcul exact. ⛔ Ne coche RIEN (règles 3/7). RÉVERSIBLE. -/
import Mathlib

/-- `H4`, lam = 50 : si `E ∈ [1.854877893489676 , 1.854881327757105]` (encadrement RATIONNEL du certificat en rationnel pur), alors
    `abs(q + E) ≤ 8` avec `q = -2.1714285714285713` (exact). Témoin du certificat : `abs(A) ≤ 0.316550677938895241858575 ≤ 8`.
    Énoncé DISCRET (`lam ≡ 2 (mod 4)`, `lam ∈ [50,400]`) ⇒ aucune continuité requise. ⛔ Ne coche RIEN. -/
theorem H4_nuclee_50 (E : ℚ) (hlo : (463719473372419 : ℚ) / 250000000000000 ≤ E) (hhi : E ≤ (370976265551421 : ℚ) / 200000000000000) :
    |((-76 : ℚ) / 35) + E| ≤ 8 := by
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- `H4`, lam = 94 : si `E ∈ [1.825170644346688 , 1.825177156865201]` (encadrement RATIONNEL du certificat en rationnel pur), alors
    `abs(q + E) ≤ 8` avec `q = -2.1714285714285713` (exact). Témoin du certificat : `abs(A) ≤ 0.346257927081883132292006 ≤ 8`.
    Énoncé DISCRET (`lam ≡ 2 (mod 4)`, `lam ∈ [50,400]`) ⇒ aucune continuité requise. ⛔ Ne coche RIEN. -/
theorem H4_nuclee_94 (E : ℚ) (hlo : (28518291317917 : ℚ) / 15625000000000 ≤ E) (hhi : E ≤ (1825177156865201 : ℚ) / 1000000000000000) :
    |((-76 : ℚ) / 35) + E| ≤ 8 := by
  rw [abs_le]
  constructor
  · linarith
  · linarith

#print axioms H4_nuclee_50
#print axioms H4_nuclee_94
