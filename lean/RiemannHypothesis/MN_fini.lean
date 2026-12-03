/-
# Énoncé **FINI** du certificat de `[C3-13n]` — somme alternée de Laguerre en `0` — **SANS Mathlib** (core Lean 4)

⚠ **Pourquoi ce fichier n'importe PAS `Mathlib`** (mesure du 2026-10-10, cycle 2541) : le worker Lean du harnais a
rendu **`TIMEOUT` (600 s)** sur la version précédente (`import Mathlib`) — or le dépôt n'a **AUCUN olean Mathlib bâti**
(`.lake/build/lib/lean` = 0 fichier, vérifié) ⇒ tout `import Mathlib` déclenche une **construction complète de
Mathlib** ⇒ dépasse le budget. Cette version **core-only** (Init) s'élabore en **quelques secondes** (mesuré : 2,6 s).

Objet (ligne `L4` de la soumission) : `S_m(0) = Σ_{k ≤ m} (-1)^k` vaut **`1` si `m` est PAIR** et **`0` si `m` est
IMPAIR**. Conséquence finie/algébrique : pour `N` **IMPAIR**, `m = N - 1` est **pair** ⇒ `G_N(0) = e^0·S_{N-1}(0) = 1`
⇒ `M_N ≥ 1` ; joint à `M_N ≤ 1` (certificat d'arithmétique d'intervalles) cela donne **`M_N = 1` EXACTEMENT**.
-/

/-- `alt k = (-1)^k` sur `ℤ` : `alt 0 = 1`, `alt (k+1) = -alt k`. -/
def alt : Nat → Int
  | 0 => 1
  | n + 1 => -alt n

/-- `S m = Σ_{k ≤ m} (-1)^k` (somme alternée INCLUSIVE) : `S 0 = 1`, `S (n+1) = S n + alt (n+1)`. -/
def S : Nat → Int
  | 0 => 1
  | n + 1 => S n + alt (n + 1)

/-- Deux pas d'alternance s'annulent : `alt (n+1) + alt (n+2) = 0`. -/
theorem alt_deux_pas (n : Nat) : alt (n + 1) + alt (n + 2) = 0 := by
  simp only [alt]
  rw [Int.neg_neg]
  exact Int.add_left_neg (alt n)

/-- La somme alternée INCLUSIVE est **périodique de période 2** : `S (n+2) = S n`. -/
theorem S_add_two (n : Nat) : S (n + 2) = S n := by
  simp only [S]
  rw [Int.add_assoc, alt_deux_pas n, Int.add_zero]

/-- `alt (2m) = 1` : l'alternance vaut `1` aux indices **PAIRS**. -/
theorem alt_even : ∀ m : Nat, alt (2 * m) = 1
  | 0 => rfl
  | m + 1 => by
    rw [Nat.mul_succ]
    have h : alt (2 * m + 2) = alt (2 * m) := by
      simp only [alt, Int.neg_neg]
    rw [h, alt_even m]

/-- `alt (2m+1) = -1` : l'alternance vaut `-1` aux indices **IMPAIRS**. -/
theorem alt_odd (m : Nat) : alt (2 * m + 1) = -1 := by
  simp only [alt, alt_even m]

/-- **Somme alternée INCLUSIVE, ordre PAIR** : `S (2m) = 1`. -/
theorem S_even : ∀ m : Nat, S (2 * m) = 1
  | 0 => rfl
  | m + 1 => by
    rw [Nat.mul_succ, S_add_two (2 * m)]
    exact S_even m

/-- **Somme alternée INCLUSIVE, ordre IMPAIR** : `S (2m+1) = 0`. -/
theorem S_odd (m : Nat) : S (2 * m + 1) = 0 := by
  have h : S (2 * m + 1) = S (2 * m) + alt (2 * m + 1) := rfl
  rw [h, S_even m, alt_odd m]
  exact Int.add_right_neg 1

/-- **Énoncé FINI du certificat** : `N = 2m+1` IMPAIR ⇒ `N - 1 = 2m` PAIR ⇒ bord `G_N(0) = 1` (`M_N ≥ 1`). -/
theorem G_au_bord_impair (m : Nat) : S (2 * m) = 1 := S_even m

/-- Contrôle NÉGATIF de l'énoncé : l'ordre IMPAIR donne `0` ⇒ `M_N = 1` **uniquement** pour `N` impair. -/
theorem bord_pair_nul (m : Nat) : S (2 * m + 1) = 0 := S_odd m
