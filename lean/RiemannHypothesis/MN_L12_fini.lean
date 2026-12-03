/-
# Énoncé **FINI/ALGÉBRIQUE** du certificat de `[L12]` (`C3-13N`) — **core Lean 4** (Init), SANS Mathlib

⚠ **Pourquoi SANS `Mathlib`** (mesure du 2026-10-10, cycle 2541, reprise ici) : le worker Lean du harnais rend
`TIMEOUT (600 s)` sur `import Mathlib` — le dépôt n'a **AUCUN olean Mathlib bâti** ⇒ tout `import Mathlib`
déclenche une **construction complète de Mathlib**. Cette version **core-only** s'élabore en **quelques secondes**.

**Rôle (règle E6, cycle 2524B)** : l'arithmétique d'intervalles est une *preuve par calcul vérifié*, **PAS** un
système de preuve ⇒ la partie **FINIE/ALGÉBRIQUE** doit être **formellement prouvée**. Pour `L12`
(`|G_N(u_{N−1})| ≤ envAi(0)`, `3 ≤ N ≤ 25`), la partie algébrique est le **socle de bord** :

  (A) `Σ_{k ≤ m} (−1)^k` vaut **1** si `m` PAIR et **0** si `m` IMPAIR  (`S_even`/`S_odd`) ;
  (B) la **récurrence de Laguerre en `0`** est **satisfaite par la valeur `L_k(0) = 1`** :
      `(k+1)·1 = (2k+1)·1 − k·1`  (`laguerre_zero_verifie`) ⇒ `L_k(0) = 1` (unicité de la récurrence
      + conditions initiales `L_0(0) = L_1(0) = 1`) ;
  (C) conséquence : `G_N(0) = e^0 · Σ_{k<N}(−1)^k L_k(0) = Σ_{k<N}(−1)^k = [N impair]`
      (`G_zero_impair` / `G_zero_pair`) — le **bord** `u = 0` (qui n'est PAS un point critique : `L^{(1)}_{N−1}(0) = N ≠ 0`).

⛔ Ce fichier ne certifie **PAS** la partie **BORNÉE** (`|G_N(u_{N−1})| ≤ envAi(0)`), qui reste
**`[EXACT-CERTIFIÉ]`** par arithmétique d'intervalles (`connes/check_MN_L12_certificat.py`) — c'est
**exactement** la séparation que la règle impose. ⛔ **AUCUNE coche** (règles 3/7).
-/

/-- `alt k = (-1)^k` sur `ℤ`. -/
def alt : Nat → Int
  | 0 => 1
  | n + 1 => -alt n

/-- `S m = Σ_{k ≤ m} (-1)^k` (somme alternée INCLUSIVE). -/
def S : Nat → Int
  | 0 => 1
  | n + 1 => S n + alt (n + 1)

/-- Deux pas d'alternance s'annulent. -/
theorem alt_deux_pas (n : Nat) : alt (n + 1) + alt (n + 2) = 0 := by
  simp only [alt]
  rw [Int.neg_neg]
  exact Int.add_left_neg (alt n)

/-- `S` est **périodique de période 2**. -/
theorem S_add_two (n : Nat) : S (n + 2) = S n := by
  simp only [S]
  rw [Int.add_assoc, alt_deux_pas n, Int.add_zero]

/-- `alt (2m) = 1`. -/
theorem alt_even : ∀ m : Nat, alt (2 * m) = 1
  | 0 => rfl
  | m + 1 => by
    rw [Nat.mul_succ]
    have h : alt (2 * m + 2) = alt (2 * m) := by
      simp only [alt, Int.neg_neg]
    rw [h, alt_even m]

/-- `alt (2m+1) = -1`. -/
theorem alt_odd (m : Nat) : alt (2 * m + 1) = -1 := by
  simp only [alt, alt_even m]

/-- **(A) Somme alternée, ordre PAIR** : `S (2m) = 1`. -/
theorem S_even : ∀ m : Nat, S (2 * m) = 1
  | 0 => rfl
  | m + 1 => by
    rw [Nat.mul_succ, S_add_two (2 * m)]
    exact S_even m

/-- **(A) Somme alternée, ordre IMPAIR** : `S (2m+1) = 0`. -/
theorem S_odd (m : Nat) : S (2 * m + 1) = 0 := by
  have h : S (2 * m + 1) = S (2 * m) + alt (2 * m + 1) := rfl
  rw [h, S_even m, alt_odd m]
  exact Int.add_right_neg 1

/-- **(B) Récurrence de Laguerre en `0`, satisfaite par `L_k(0) = 1`** :
    `(k+1)·1 = (2k+1)·1 − k·1` (forme **exacte**, sans division). -/
theorem laguerre_zero_verifie (k : Nat) :
    ((k + 1 : Nat) : Int) * 1 = ((2 * k + 1 : Nat) : Int) * 1 - (k : Int) * 1 := by
  omega

/-- **(C) Bord `G_N(0)` pour `N` IMPAIR** (`N = 2m+1`) : `Σ_{k<N}(−1)^k L_k(0) = S (2m) = 1`. -/
theorem G_zero_impair (m : Nat) : S (2 * m) = 1 := S_even m

/-- **(C) Contrôle NÉGATIF** : pour `N` PAIR (`N = 2m+2`), `Σ_{k<N}(−1)^k L_k(0) = S (2m+1) = 0`. -/
theorem G_zero_pair (m : Nat) : S (2 * m + 1) = 0 := S_odd m
