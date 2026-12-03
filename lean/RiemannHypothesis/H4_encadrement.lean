/-
  ⚠ NE PAS ÉDITER À LA MAIN sans recompiler : `lake env lean RiemannHypothesis/H4_encadrement.lean`.

  `H4_encadrement.lean` — **ENCADREMENT RATIONNEL de `e^{−lam}` TRANSFÉRÉ depuis `e^{−1}`**, formellement.
  Objet : la seule entrée irrationnelle du certificat `H4` (rationnel pur) est `e^{−lam}` (lam **entier**). Ici Lean prouve
  l'**implication** : si `e^{−1} ∈ [lo, hi]` (encadrement élémentaire, cf. LEMME de série alternée) alors
  `e^{−lam} ∈ [lo^lam, hi^lam]` — c'est le **transfert par puissances**, exact, sans aucune hypothèse cachée.
  ⚠ Reste HORS Lean (acte OUVERT nommé) : l'**encadrement de `e^{−1}`** lui-même (série alternée, formalisable via
  `Real.exp_bound`) — il est donné en **hypothèse explicite** dans les corollaires, jamais supposé en silence.
  ⛔ Ne coche RIEN (règles 3/7). RÉVERSIBLE.
-/
import Mathlib

/-- **Pont exponentiel EXACT** : `exp (−(n:ℝ)) = (exp (−1))^n`. -/
lemma exp_neg_nat (n : ℕ) : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, neg_add, Real.exp_add, ih, pow_succ]

/-- **Encadrement transféré aux puissances** : `e^{−1} ∈ [lo, hi]` (avec `0 ≤ lo`) ⇒ `e^{−lam} ∈ [lo^lam, hi^lam]`. -/
lemma exp_neg_bounds (lo hi : ℝ) (h0 : 0 ≤ lo) (h1 : lo ≤ Real.exp (-1)) (h2 : Real.exp (-1) ≤ hi)
    (n : ℕ) : lo ^ n ≤ Real.exp (-(n : ℝ)) ∧ Real.exp (-(n : ℝ)) ≤ hi ^ n := by
  have hpow : lo ^ n ≤ (Real.exp (-1)) ^ n ∧ (Real.exp (-1)) ^ n ≤ hi ^ n := by
    have he : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
    have hhi : (0 : ℝ) ≤ hi := le_trans (le_of_lt he) h2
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

/-- `e^{−1}` : encadrement RATIONNEL (LEMME de série alternée — **donné en hypothèse**, cf. acte ouvert). -/
theorem H4_exp_neg_50_bounds
    (h1 : (36787944 : ℝ) / 100000000 ≤ Real.exp (-1))
    (h2 : Real.exp (-1) ≤ (36787945 : ℝ) / 100000000) :
    ((36787944 : ℝ) / 100000000) ^ 50 ≤ Real.exp (-(50 : ℝ)) ∧
      Real.exp (-(50 : ℝ)) ≤ ((36787945 : ℝ) / 100000000) ^ 50 :=
  exp_neg_bounds _ _ (by norm_num) h1 h2 50

/-- Idem pour `lam = 94` (lam du **pire cas** du certificat). -/
theorem H4_exp_neg_94_bounds
    (h1 : (36787944 : ℝ) / 100000000 ≤ Real.exp (-1))
    (h2 : Real.exp (-1) ≤ (36787945 : ℝ) / 100000000) :
    ((36787944 : ℝ) / 100000000) ^ 94 ≤ Real.exp (-(94 : ℝ)) ∧
      Real.exp (-(94 : ℝ)) ≤ ((36787945 : ℝ) / 100000000) ^ 94 :=
  exp_neg_bounds _ _ (by norm_num) h1 h2 94

/-- **Encadrement RATIONNEL de `e^{−1}`** (série alternée, rendu **formel** via `Real.exp_bound`) ⇒ l'entrée
    irrationnelle du certificat est **dans le noyau**. -/
theorem exp_neg_one_bounds :
    (36787944 : ℝ) / 100000000 ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ (36787945 : ℝ) / 100000000 := by
  have h := Real.exp_bound (x := (-1 : ℝ)) (n := 14) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith [abs_le.mp h |>.1, abs_le.mp h |>.2]

#print axioms exp_neg_one_bounds

#print axioms exp_neg_bounds
#print axioms H4_exp_neg_50_bounds
#print axioms H4_exp_neg_94_bounds

/-- **COROLLAIRE INCONDITIONNEL** : `e^{-50} \in [(36787944/1e8)^50, (36787945/1e8)^50]` — plus AUCUNE hypothèse
    (dérivé de `exp_neg_one_bounds`, lui-même prouvé via `Real.exp_bound`). -/
theorem H4_exp_neg_50_bounds_uncond :
    ((36787944 : ℝ) / 100000000) ^ 50 ≤ Real.exp (-(50 : ℝ)) ∧
      Real.exp (-(50 : ℝ)) ≤ ((36787945 : ℝ) / 100000000) ^ 50 :=
  H4_exp_neg_50_bounds exp_neg_one_bounds.1 exp_neg_one_bounds.2

/-- **COROLLAIRE INCONDITIONNEL** (lam = 94, pire cas du certificat) — idem, sans hypothèse. -/
theorem H4_exp_neg_94_bounds_uncond :
    ((36787944 : ℝ) / 100000000) ^ 94 ≤ Real.exp (-(94 : ℝ)) ∧
      Real.exp (-(94 : ℝ)) ≤ ((36787945 : ℝ) / 100000000) ^ 94 :=
  H4_exp_neg_94_bounds exp_neg_one_bounds.1 exp_neg_one_bounds.2

#print axioms H4_exp_neg_50_bounds_uncond
#print axioms H4_exp_neg_94_bounds_uncond
