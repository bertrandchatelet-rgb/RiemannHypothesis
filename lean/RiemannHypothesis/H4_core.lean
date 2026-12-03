/-
  `H4` — **NOYAU ARITHMÉTIQUE FORMEL (CORE-ONLY, SANS Mathlib)** — 2026-10-14 (Route C du plan `H4` analytique).

  ⚠ Les fichiers `H4_{rationnel,encadrement,X_rationnel}.lean` font `import Mathlib` ⇒ `rc = 1`
  (« unknown module prefix 'Mathlib' » ; Mathlib absent du toolchain) ⇒ **CE fichier les remplace**
  par un noyau **core** (`omega`), `rc = 0`, **aucun `sorry`** — même patron que `MN_L12_fini.lean`.

  Objet : la **DERNIÈRE inégalité** du certificat `H4` (lam = 50, **pire cas** de la chaîne uniforme) :
  `A(50) = q + E`, avec `q = −76/35` (EXACT, `q = (½λ−N) − 19w/70` en lam=50) et
  `E ∈ [1,854877893489676 ; 1,854881327757105]` (encadrement **RATIONNEL** du certificat en rationnel pur).
  ⇒ prouver `|q + E| ≤ 8` (⇔ `T_B(50) ≤ 4/π`). Échelle entière ×(35·10^15) pour `omega`.

  ⛔ Ne coche RIEN (règles 3/7). RÉVERSIBLE.
-/

/-- `H4` (lam = 50) : `|q + E| ≤ 8`, à l'échelle entière ×(35·10^15).
    `q·(35·10^15) = −76·10^15 = −76000000000000000` (EXACT : `q = −76/35`).
    `E·(35·10^15) ∈ [64920726272138660 ; 64920846471498675]`
      ⇔ `E ∈ [1,854877893489676 ; 1,854881327757105]` (encadrement RATIONNEL du certificat). -/
theorem H4_lambda50_abs_le_8 (E : Int)
    (hlo : 64920726272138660 ≤ E) (hhi : E ≤ 64920846471498675) :
    -280000000000000000 ≤ -76000000000000000 + E
      ∧ -76000000000000000 + E ≤ 280000000000000000 := by
  omega

/-- **NON-VACUITÉ** : l'encadrement de `E` est **atteignable** (les 2 bornes sont licites) ⇒ la porte
    ci-dessus n'est pas vide (une porte qui ne peut pas échouer ne garde rien). -/
theorem H4_lambda50_bornes_atteignables :
    (64920726272138660 : Int) ≤ 64920846471498675 := by
  omega
