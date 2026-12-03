/- ⚠ GÉNÉRÉ par `logs/_tmp_gen_compose.sh` (item 2 : COMPOSITION).
   `H4_composition.lean` — ÉNONCÉ **SANS HYPOTHÈSE DE BORD** : la borne du bord `E ∈ [·,·]` est
   **SUPPRIMÉE**, remplacée par les bornes de `Real.exp` **PROUVÉES** ici (`Real.exp_bound` → `exp_neg_bounds`).
   Seule reste la borne arithmétique `|X| ≤ XB` (résidu (b) : tables exactes, hors noyau).
   lam = 94 : même énoncé (bornes `^94`), même preuve. ⛔ Ne coche RIEN ; RÉVERSIBLE. -/
import Mathlib

/-- Pont exact : `exp (−(n:ℝ)) = (exp (−1))^n`. -/
lemma exp_neg_nat (n : ℕ) : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, neg_add, Real.exp_add, ih, pow_succ]

/-- Encadrement RATIONNEL de `e^{−1}` (série alternée, formel via `Real.exp_bound`). -/
theorem exp_neg_one_bounds :
    (36787944 : ℝ) / 100000000 ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ (36787945 : ℝ) / 100000000 := by
  have h := Real.exp_bound (x := (-1 : ℝ)) (n := 14) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith [abs_le.mp h |>.1, abs_le.mp h |>.2]

/-- Transfert : `e^{−1} ∈ [lo,hi]` (`0 ≤ lo`) ⇒ `e^{−lam} ∈ [lo^lam, hi^lam]`. -/
lemma exp_neg_bounds (lo hi : ℝ) (h0 : 0 ≤ lo) (h1 : lo ≤ Real.exp (-1))
    (h2 : Real.exp (-1) ≤ hi) (n : ℕ) :
    lo ^ n ≤ Real.exp (-(n : ℝ)) ∧ Real.exp (-(n : ℝ)) ≤ hi ^ n := by
  have he : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  have hhi : (0 : ℝ) ≤ hi := le_trans (le_of_lt he) h2
  have hpow : lo ^ n ≤ (Real.exp (-1)) ^ n ∧ (Real.exp (-1)) ^ n ≤ hi ^ n := by
    constructor
    · induction n with
  | zero => simp
      | succ k ih =>
          have hlok : (0 : ℝ) ≤ lo ^ k := by positivity
          rw [pow_succ, pow_succ]
          calc lo ^ k * lo ≤ lo ^ k * Real.exp (-1) := mul_le_mul_of_nonneg_left h1 hlok
            _ ≤ (Real.exp (-1)) ^ k * Real.exp (-1) := mul_le_mul_of_nonneg_right ih (le_of_lt he)
    · induction n with
  | zero => simp
      | succ k ih =>
          have hek : (0 : ℝ) ≤ (Real.exp (-1)) ^ k := by positivity
          rw [pow_succ, pow_succ]
          calc (Real.exp (-1)) ^ k * Real.exp (-1) ≤ (Real.exp (-1)) ^ k * hi :=
                mul_le_mul_of_nonneg_left h2 hek
            _ ≤ hi ^ k * hi := mul_le_mul_of_nonneg_right ih hhi
  rw [exp_neg_nat]
  exact hpow

/-- **Produit borné** : `0 ≤ a`, `a ≤ hi`, `0 ≤ an`, `|b| ≤ an` ⇒ `|a·b| ≤ hi·an`. -/
lemma prod_bound {a b hi an : ℝ} (ha : 0 ≤ a) (hae : a ≤ hi) (han : 0 ≤ an)
    (hb : |b| ≤ an) : |a * b| ≤ hi * an := by
  have hhi : (0 : ℝ) ≤ hi := le_trans ha hae
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul hae hb (abs_nonneg b) hhi


/-- **COMPOSITION lam = 50 — SANS HYPOTHÈSE DE BORD** : `|X| ≤ 9.617001935203553e+21` ⇒ `|(−76/35) + e^{−50}·X| ≤ 8`.
    La borne de bord est **PROUVÉE** (`Real.exp_bound`). -/
theorem H4_compose_50 (X : ℝ) (hX : |X| ≤ (961700193520355251742069253503859747870339 : ℝ) / 100000000000000000000) :
    |(-76 / 35 : ℝ) + Real.exp (-(50 : ℝ)) * X| ≤ 8 := by
  have hb := (exp_neg_bounds _ _ (by norm_num) exp_neg_one_bounds.1 exp_neg_one_bounds.2 50).2
  have he0 : (0 : ℝ) ≤ Real.exp (-(50 : ℝ)) := le_of_lt (Real.exp_pos _)
  have hXB : (0 : ℝ) ≤ (961700193520355251742069253503859747870339 : ℝ) / 100000000000000000000 := by norm_num
  have hp : |Real.exp (-(50 : ℝ)) * X| ≤ ((36787945 : ℝ) / 100000000) ^ 50 * ((961700193520355251742069253503859747870339 : ℝ) / 100000000000000000000) :=
    prod_bound he0 hb hXB hX
  have hfin : (76 / 35 : ℝ) + ((36787945 : ℝ) / 100000000) ^ 50 * ((961700193520355251742069253503859747870339 : ℝ) / 100000000000000000000) ≤ 8 := by norm_num
  have hp2 := abs_le.mp hp
  rw [abs_le]
  constructor
  · linarith [hp2.1, hfin]
  · linarith [hp2.2, hfin]

#print axioms H4_compose_50
