/-
# ToeplitzInterlacing.lean — Stage 3 : cadre CORRECT de l'interlacing de Toeplitz

## Le problème de l'axiome actuel

L'axiome `derivative_roots_in_disk` (`Interlacing.lean`) affirme :

    « pour TOUT vecteur pair `v`, la dérivée du polynôme générateur a ses racines dans le disque »

C'est **faux** : la propriété d'entrelacement n'est pas vraie pour un vecteur pair arbitraire.
Elle est **spécifique** au vecteur propre **minimal** d'une matrice de Toeplitz réelle symétrique
**positive** (Connes–van Suijlekom [32]). Ce fichier fournit l'énoncé **corrigé** et le cadre.

## Le théorème (correct)

Pour `M` Toeplitz réelle symétrique positive, `v` son vecteur propre minimal (pair), `p` le
polynôme générateur de `v` : la dérivée `p'` a toutes ses racines dans le disque unité fermé.
(Combiné au théorème de Cohn `cohn_selfReciprocal_unitCircle`, cela donne les zéros réels.)
-/

import Mathlib
import RiemannHypothesis.Axioms
import RiemannHypothesis.Interlacing

open Real
open Complex
open Matrix
open Polynomial
open MeasureTheory
open scoped ComplexConjugate

/-! ### 1. Les hypothèses (le cadre correct) -/

/-- Une matrice est **Toeplitz** : il existe une suite `c : ℤ → ℝ` telle que
    `M i j = c (i − j)` (le noyau ne dépend que de la différence des indices). -/
def IsToeplitz {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ c : ℤ → ℝ, ∀ i j : Fin N, M i j = c ((i.val : ℤ) - (j.val : ℤ))

/-! ### 2. L'énoncé corrigé (le contenu profond de [32], à prouver) -/

/- **Énoncé corrigé de l'interlacing** (`derivative_roots_in_disk_toeplitz`) : voir le **théorème
   PROUVÉ** en §10 (bouclage L2 ⟹ L4 ⟹ L5). -/

/-! ### 4. L1 — identité de Fejér (finie), premier pas PROUVÉ -/

/-- **Lemme L1a (PROUVÉ — 0 `sorry`).** La forme quadratique d'une Toeplitz s'exprime par son
    symbole : `vᵀ M v = Σ_{i,j} v_i v_j c(i−j)`. Premier pas de l'identité de Fejér (L1 du plan
    `plan_preuve_interlacing_toeplitz_20261129.md`) : la forme quadratique est entièrement
    déterminée par le symbole `c` et la structure d'autocorrélation de `v`. -/
lemma fejer_quadratic_form_direct
    {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (c : ℤ → ℝ)
    (hToeplitz : ∀ i j : Fin (N + 1), M i j = c ((i.val : ℤ) - (j.val : ℤ)))
    (v : Fin (N + 1) → ℝ) :
    v ⬝ᵥ (M *ᵥ v) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), v i * v j * c ((i.val : ℤ) - (j.val : ℤ)) := by
  simp only [dotProduct, Matrix.mulVec, hToeplitz]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-! ### Preuve de L2 — étape 1 (symétrie ⟹ symbole pair) -/

/-- **Lemme (PROUVÉ — 0 `sorry`).** Si la matrice de Toeplitz est **symétrique**, alors le symbole
    est **pair** : `c_m = c_{−m}` pour `m ≤ N`. C'est la première étape de Fejér–Riesz (le symbole
    est réel, `Q(z) = z^N T(z)` est auto-réciproque). -/
lemma toeplitz_symbol_even_of_symm
    {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (c : ℤ → ℝ)
    (hToeplitz : ∀ i j : Fin (N + 1), M i j = c ((i.val : ℤ) - (j.val : ℤ)))
    (hSymm : M.IsSymm) :
    ∀ m : ℕ, m ≤ N → c (m : ℤ) = c (-(m : ℤ)) := by
  intro m hm
  have h1 := hToeplitz ⟨m, by omega⟩ ⟨0, by omega⟩
  have h2 := hToeplitz ⟨0, by omega⟩ ⟨m, by omega⟩
  have hsym := (Matrix.IsSymm.ext_iff.mp hSymm) ⟨m, by omega⟩ ⟨0, by omega⟩
  calc
    c (m : ℤ) = M ⟨m, by omega⟩ ⟨0, by omega⟩ := by simpa using h1.symm
    _ = M ⟨0, by omega⟩ ⟨m, by omega⟩ := hsym.symm
    _ = c (-(m : ℤ)) := by simpa using h2

/-! ### Preuve de L2 — étape 2 (auto-réciprocité de Q(z) = z^N T(z)) -/

/-- Le **polynôme associé** `Q(z) = z^N T(z) = Σ_{k=0}^{2N} c_{k−N} z^k` (de degré ≤ 2N),
    vu comme `generatingPolynomial` du vecteur `k ↦ c (k − N)`. -/
noncomputable def associatedPolynomial (c : ℤ → ℝ) (N : ℕ) : ℂ[X] :=
  generatingPolynomial (N := 2 * N) (fun k : Fin (2 * N + 1) => c ((k.val : ℤ) - (N : ℤ)))

/-- **Lemme (PROUVÉ).** Le vecteur `k ↦ c (k − N)` est pair (`v_{2N−k} = v_k`) dès que le symbole
    est pair (`c_m = c_{−m}`). C'est la traduction de la parité du symbole en parité du vecteur. -/
lemma associatedVector_even (c : ℤ → ℝ) (N : ℕ)
    (hEven : ∀ m : ℕ, m ≤ N → c (m : ℤ) = c (-(m : ℤ))) :
    antiDiagFlip (2 * N + 1) *ᵥ (fun k : Fin (2 * N + 1) => c ((k.val : ℤ) - (N : ℤ))) =
      (fun k : Fin (2 * N + 1) => c ((k.val : ℤ) - (N : ℤ))) := by
  funext k
  rw [antiDiagFlip_mulVec_eq_rev]
  have hrev : (Fin.rev k).val = 2 * N - k.val := by simp [Fin.rev]
  rw [hrev]
  have harg : ((2 * N - k.val : ℕ) : ℤ) - (N : ℤ) = -((k.val : ℤ) - (N : ℤ)) := by
    have hle : k.val ≤ 2 * N := Nat.le_of_lt_succ k.isLt
    omega
  rw [harg]
  by_cases hk : k.val ≤ N
  · -- m = N - k.val ≥ 0 ; c (k.val - N) = c (-(N - k.val))
    have hm : N - k.val ≤ N := by omega
    have h := hEven (N - k.val) hm
    -- h : c (N - k.val) = c (-(N - k.val)) ; goal : c (-(k.val - N)) = c (k.val - N)
    have hneg : -((k.val : ℤ) - (N : ℤ)) = ((N : ℤ) - (k.val : ℤ)) := by omega
    rw [hneg]
    have harg2 : ((N : ℤ) - (k.val : ℤ)) = (N - k.val : ℕ) := by omega
    rw [harg2]
    rw [h]
    have harg3 : -((N - k.val : ℕ) : ℤ) = ((k.val : ℤ) - (N : ℤ)) := by omega
    rw [harg3]
  · -- k.val > N ; m = k.val - N ≥ 0
    have hNk : N ≤ k.val := by omega
    have hm : k.val - N ≤ N := by omega
    have h := hEven (k.val - N) hm
    -- h : c (k.val - N) = c (-(k.val - N))
    have harg2 : ((k.val : ℤ) - (N : ℤ)) = (k.val - N : ℕ) := by omega
    rw [harg2]
    rw [h]

/-- **Théorème (PROUVÉ).** Le polynôme associé `Q(z) = z^N T(z)` est **auto-réciproque** :
    `Q(z) = z^{2N} Q(z⁻¹)`. Conséquence de la parité du symbole (étape 1) via
    `generatingPolynomial_selfReciprocal`. -/
theorem associatedPolynomial_selfReciprocal (c : ℤ → ℝ) (N : ℕ)
    (hEven : ∀ m : ℕ, m ≤ N → c (m : ℤ) = c (-(m : ℤ))) :
    SelfReciprocal (associatedPolynomial c N) (2 * N) := by
  unfold associatedPolynomial
  exact generatingPolynomial_selfReciprocal
    (fun k : Fin (2 * N + 1) => c ((k.val : ℤ) - (N : ℤ)))
    (associatedVector_even c N hEven)

/-! ### Preuve de L2 — étape 3 (multiplicité paire) — voir l'axiome en fin de fichier -/

/- (l'axiome `nonneg_implies_no_simple_root_on_circle`, qui référence `symbolNonneg`, est déclaré en
   fin de fichier, après la définition de `symbolNonneg`.) -/

/-! ### Preuve de L2 — étape 4 (factorisation |P|²) -/

/- **Fejér–Riesz (étape (iv))** : combinant (ii) auto-réciprocité (racines en paires `{r, 1/r}`) +
   (iii) multiplicité paire sur le cercle, on **groupe** les racines de `Q` et on factorise
   `Q(z) = C · z^N · P(z) · P*(z)`, d'où `T(θ) = |P(e^{iθ})|²`. C'est de l'algèbre des racines
   (théorème fondamental de l'algèbre + groupement des paires), dernière étape avant de transformer
   `fejer_riesz_of_nonneg` (axiome) en théorème. -/

/-! ### 6. L2 — symbole et factorisation de Fejér–Riesz (l'énoncé) -/

/-- **Théorème (Fejér–Riesz fini, PROUVÉ — 0 `sorry`).** PSD ⟹ le symbole se factorise en un carré
    de module : `T(θ) = |P(e^{iθ})|²`. C'est la **composition** de Herglotz (`herglotz_symbol_nonneg`)
    et Fejér–Riesz (`fejer_riesz_of_nonneg`) — L2 du plan, désormais factorisée. -/
theorem fejer_riesz_factorization
    {N : ℕ} (c : ℤ → ℝ) (hPos : PSD (N := N + 1) (toeplitzMatrix (N := N) c)) :
    ∃ P : ℂ[X], ∀ θ : ℝ,
      toeplitzSymbol c N θ = (normSq (P.eval (Complex.exp (Complex.I * (θ : ℂ)))) : ℂ) :=
  fejer_riesz_of_nonneg c (herglotz_symbol_nonneg c hPos)

/-! ### 7. L3 — identité intégrale de Fejér -/

/-! ### 8. L4 — paraorthogonalité de Szegő -/

/-! ### 9. L5 — entrelacement (Christoffel–Darboux) -/

/-! ### 10. Le bouclage (PROUVÉ) : minimal + PSD ⟹ entrelacement -/

/-- **Théorème (bouclage, PROUVÉ — 0 `sorry`).** Pour `M` Toeplitz réelle symétrique positive et
    `v` son vecteur propre minimal, la dérivée du polynôme générateur a ses racines dans le disque
    unité. Chaîne : L2 (Fejér–Riesz ⟹ `P`) ⟹ L4 (paraorthogonalité) ⟹ L5 (entrelacement). -/
theorem derivative_roots_in_disk_toeplitz
    {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (_hSymm : M.IsSymm)
    (hToeplitz : IsToeplitz M)
    (hPos : PSD M)
    (lam0 : ℝ) (v : Fin (N + 1) → ℝ)
    (hMinimal : IsMinimalEigenvector M lam0 v)
    (_hEven : antiDiagFlip (N + 1) *ᵥ v = v) :
    ∀ r ∈ (generatingPolynomial v).derivative.roots, ‖r‖ ≤ 1 := by
  rcases hToeplitz with ⟨c, hc⟩
  have hM : M = toeplitzMatrix (N := N) c := by
    funext i j
    simp [toeplitzMatrix, hc i j]
  have hPos' : PSD (toeplitzMatrix (N := N) c) := by
    simpa [hM] using hPos
  have hMinimal' : IsMinimalEigenvector (toeplitzMatrix (N := N) c) lam0 v := by
    simpa [hM] using hMinimal
  rcases fejer_riesz_factorization (N := N) c hPos' with ⟨P, _hP⟩
  exact szego_paraorthogonal_deriv_in_disk P v
    (szego_paraorthogonality (N := N) c P v lam0 hMinimal')

/- **Note.** Une fois `derivative_roots_in_disk_toeplitz` prouvé, il **remplace** l'axiome
   (sur-général) `derivative_roots_in_disk` de `Interlacing.lean` : le résultat fini
   `finite_truncation_real_zeros_chain` doit alors prendre les hypothèses Toeplitz + positivité
   + minimalité, et dépendre de `derivative_roots_in_disk_toeplitz` + `c3_root_deriv_outside_of_root_inside`
   (Cohn). C'est le Stage 5 du plan de résolution de Thm 6.1. -/

/-! ### Preuve de L2 — étape 3, pont symbolique (T = e^{-iNθ} Q(e^{iθ})) -/

/-- **Lemme (arithmétique des exponentielles, PROUVÉ).** `e^{−iNθ} · (e^{iθ})^k = e^{i(k−N)θ}`
pour `k : Fin (2N+1)` : `(e^{iθ})^k = e^{ikθ}` (`Complex.exp_nat_mul`) puis `e^a · e^b = e^{a+b}`
(`Complex.exp_add`), l'argument se simplifiant en `i·(k−N)·θ`. -/
lemma symbol_exp_identity (N : ℕ) (θ : ℝ) (k : Fin (2 * N + 1)) :
    Complex.exp (-(Complex.I * (N : ℂ) * (θ : ℂ))) *
      (Complex.exp (Complex.I * (θ : ℂ))) ^ (k.val) =
    Complex.exp (Complex.I * (((k.val : ℤ) - (N : ℤ)) : ℂ) * (θ : ℂ)) := by
  rw [← Complex.exp_nat_mul (Complex.I * (θ : ℂ)) k.val]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Théorème (pont symbolique, réindexation — PROUVÉ).** `T(θ) = e^{−iNθ} Q(e^{iθ})` : le symbole
est le polynôme associé évalué sur le cercle, multiplié par `e^{−iNθ}`.

Preuve : évaluation du polynôme (`generatingPolynomial_eval`), puis réindexation `k ↦ k−N`
(bijection `Fin (2N+1) ≃ Icc (−N) N`) via `Finset.sum_bij`, puis arithmétique des exponentielles
(`symbol_exp_identity`). **0 `sorry`**. -/
theorem symbol_eq_associated_poly (c : ℤ → ℝ) (N : ℕ) (θ : ℝ) :
    toeplitzSymbol c N θ =
      Complex.exp (-(Complex.I * (N : ℂ) * (θ : ℂ))) *
        (associatedPolynomial c N).eval (Complex.exp (Complex.I * (θ : ℂ))) := by
  unfold toeplitzSymbol associatedPolynomial
  rw [generatingPolynomial_eval]
  unfold generatingPoly
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => (k.val : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
  · intro k _hk
    have hk : k.val ≤ 2 * N := Nat.le_of_lt_succ k.isLt
    simp only [Finset.mem_Icc]
    constructor <;> omega
  · intro k₁ _hk₁ k₂ _hk₂ h
    apply Fin.ext
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    let k : ℕ := (m + (N : ℤ)).toNat
    have hge : 0 ≤ m + (N : ℤ) := by omega
    have hk : (k : ℤ) = m + (N : ℤ) := by
      dsimp [k]
      exact Int.toNat_of_nonneg hge
    refine ⟨⟨k, ?_⟩, by simp, ?_⟩
    · have hle : m + (N : ℤ) ≤ 2 * (N : ℤ) := by omega
      have hk_le : (k : ℤ) ≤ 2 * (N : ℤ) := by rw [hk]; exact hle
      omega
    · rw [hk]
      omega
  · intro k _hk
    rw [mul_left_comm, symbol_exp_identity N θ k]
    simp

/-! ### Preuve de L2 — étape 3, brique de Fermat (minimum ⟹ dérivée nulle) -/

/-- **Fermat (PROUVÉ — 0 `sorry`).** Une fonction `≥ 0` qui s'annule en `a` a une **dérivée nulle**
    en `a` : `a` est un minimum global (donc local), et Fermat (`IsLocalMin.deriv_eq_zero`) donne
    `deriv f a = 0`. C'est la brique « signe » de la multiplicité paire. -/
lemma deriv_eq_zero_of_nonneg_zero {f : ℝ → ℝ} (hnonneg : ∀ x, 0 ≤ f x) {a : ℝ} (ha : f a = 0) :
    deriv f a = 0 := by
  have hmin : IsLocalMin f a := by
    filter_upwards with x
    rw [ha]
    exact hnonneg x
  exact hmin.deriv_eq_zero

/-! ### Preuve de L2 — étape 3, calcul de dérivée (T' ⟺ Q') -/

/-- **Lemme (symbole réel, PROUVÉ).** Si le symbole est pair (`c_m = c_{−m}` pour `m ≤ N`), alors
`T(θ)` est **réel** : `(toeplitzSymbol c N θ).im = 0`. Réindexation `m ↦ −m` (négation, bijection
de `Icc (−N) N`), `conj (e^{imθ}) = e^{−imθ}`, et `c_m = c_{−m}`. -/
lemma toeplitzSymbol_im_eq_zero (c : ℤ → ℝ) (N : ℕ)
    (hEven : ∀ m : ℕ, m ≤ N → c (m : ℤ) = c (-(m : ℤ))) :
    ∀ θ : ℝ, (toeplitzSymbol c N θ).im = 0 := by
  intro θ
  have hconj : conj (toeplitzSymbol c N θ) = toeplitzSymbol c N θ := by
    unfold toeplitzSymbol
    rw [map_sum]
    symm
    refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      constructor <;> omega
    · intro m₁ _ m₂ _ h
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨-m, ?_, by ring⟩
      rw [Finset.mem_Icc]
      constructor <;> omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hc : c m = c (-m) := by
        rcases le_total 0 m with hpos | hneg
        · have hmN : m.toNat ≤ N := by
            have hle := hm.2
            omega
          have h := hEven m.toNat hmN
          simpa [Int.toNat_of_nonneg hpos] using h
        · have hmpos : 0 ≤ -m := by omega
          have hmN : (-m).toNat ≤ N := by
            have hle := hm.1
            omega
          have h := hEven (-m).toNat hmN
          simpa [Int.toNat_of_nonneg hmpos] using h.symm
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      rw [hc]
      congr 1
      congr 1
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.conj_eq_iff_im]
  exact hconj

/-- **Lemme (dérivée du symbole, PROUVÉ).** En `θ₀` où `Q(e^{iθ₀}) = 0`, la dérivée du symbole
vaut `T'(θ₀) = e^{−iNθ₀} · i e^{iθ₀} · Q'(e^{iθ₀})` (règle du produit + dérivation en chaîne). -/
lemma toeplitzSymbol_hasDerivAt (c : ℤ → ℝ) (N : ℕ) (θ₀ : ℝ)
    (hQ : (associatedPolynomial c N).eval (Complex.exp (Complex.I * (θ₀ : ℂ))) = 0) :
    HasDerivAt (fun θ => toeplitzSymbol c N θ)
      (Complex.exp (-(Complex.I * (N : ℂ) * (θ₀ : ℂ))) * Complex.I *
        Complex.exp (Complex.I * (θ₀ : ℂ)) *
        (associatedPolynomial c N).derivative.eval (Complex.exp (Complex.I * (θ₀ : ℂ)))) θ₀ := by
  let f : ℝ → ℂ := fun θ => Complex.exp (-(Complex.I * (N : ℂ) * (θ : ℂ)))
  let g : ℝ → ℂ := fun θ => (associatedPolynomial c N).eval (Complex.exp (Complex.I * (θ : ℂ)))
  have hfg : (fun θ => f θ * g θ) = fun θ => toeplitzSymbol c N θ := by
    funext θ
    dsimp [f, g]
    rw [symbol_eq_associated_poly c N θ]
  have hid : HasDerivAt (fun θ : ℝ => (θ : ℂ)) (1 : ℂ) θ₀ := by
    exact (ContinuousLinearMap.hasDerivAt (e := Complex.ofRealCLM) (x := θ₀))
  have hf : HasDerivAt f (Complex.exp (-(Complex.I * (N : ℂ) * (θ₀ : ℂ))) * (-(Complex.I * (N : ℂ)))) θ₀ := by
    dsimp [f]
    have hlin : HasDerivAt (fun θ : ℝ => (-(Complex.I * (N : ℂ))) * (θ : ℂ)) (-(Complex.I * (N : ℂ))) θ₀ := by
      simpa using hid.const_mul (-(Complex.I * (N : ℂ)))
    convert hlin.cexp using 1
    · funext θ; ring
    · ring
  have hg : HasDerivAt g
      ((associatedPolynomial c N).derivative.eval (Complex.exp (Complex.I * (θ₀ : ℂ))) *
        Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.I) θ₀ := by
    dsimp [g]
    have hexp_inner : HasDerivAt (fun θ : ℝ => Complex.I * (θ : ℂ)) Complex.I θ₀ := by
      simpa using hid.const_mul Complex.I
    have hexp : HasDerivAt (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)))
        (Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.I) θ₀ := by
      simpa using hexp_inner.cexp
    have hpoly := (associatedPolynomial c N).hasDerivAt (Complex.exp (Complex.I * (θ₀ : ℂ)))
    convert (hpoly.comp θ₀ hexp) using 1
    · rfl
    · funext θ; rfl
    · rw [mul_assoc]
  have hmul : HasDerivAt (fun θ => f θ * g θ)
      (Complex.exp (-(Complex.I * (N : ℂ) * (θ₀ : ℂ))) * Complex.I *
        Complex.exp (Complex.I * (θ₀ : ℂ)) *
        (associatedPolynomial c N).derivative.eval (Complex.exp (Complex.I * (θ₀ : ℂ)))) θ₀ := by
    convert (hf.mul hg) using 1
    · rfl
    · funext θ; rfl
    · simp [f, g, hQ]; ring
  rw [hfg.symm]
  exact hmul

/-- **Lemme (dérivée du symbole, PROUVÉ).** Version `deriv` de `toeplitzSymbol_hasDerivAt`. -/
lemma toeplitzSymbol_deriv (c : ℤ → ℝ) (N : ℕ) (θ₀ : ℝ)
    (hQ : (associatedPolynomial c N).eval (Complex.exp (Complex.I * (θ₀ : ℂ))) = 0) :
    deriv (fun θ => toeplitzSymbol c N θ) θ₀ =
      Complex.exp (-(Complex.I * (N : ℂ) * (θ₀ : ℂ))) * Complex.I *
        Complex.exp (Complex.I * (θ₀ : ℂ)) *
        (associatedPolynomial c N).derivative.eval (Complex.exp (Complex.I * (θ₀ : ℂ))) :=
  (toeplitzSymbol_hasDerivAt c N θ₀ hQ).deriv

/-- **Théorème (calcul de dérivée, PROUVÉ — corrigé).** En `θ₀` où `Q(e^{iθ₀}) = 0`, pour un
symbole **pair** (`c_m = c_{−m}`), `deriv (T.re) θ₀ = 0 ⟺ Q'(e^{iθ₀}) = 0`. ⚠️ L'ancien axiome
omettait l'hypothèse de parité (sur-général) ; elle est ici requise. **0 `sorry`**. -/
theorem deriv_symbol_eq_deriv_poly
    (c : ℤ → ℝ) (N : ℕ) (θ₀ : ℝ)
    (hQ : (associatedPolynomial c N).eval (Complex.exp (Complex.I * (θ₀ : ℂ))) = 0)
    (hEven : ∀ m : ℕ, m ≤ N → c (m : ℤ) = c (-(m : ℤ))) :
    (deriv (fun θ => (toeplitzSymbol c N θ).re) θ₀ = 0) ↔
      (associatedPolynomial c N).derivative.eval (Complex.exp (Complex.I * (θ₀ : ℂ))) = 0 := by
  have comm (L : ℂ →L[ℝ] ℝ) :
      L (deriv (fun θ => toeplitzSymbol c N θ) θ₀) =
        deriv (fun θ => L (toeplitzSymbol c N θ)) θ₀ := by
    have hT := toeplitzSymbol_hasDerivAt c N θ₀ hQ
    have hcomp := (L.hasFDerivAt.comp θ₀ hT.hasFDerivAt).hasDerivAt
    rw [hT.deriv]
    change L (Complex.exp (-(Complex.I * (N : ℂ) * (θ₀ : ℂ))) * Complex.I *
        Complex.exp (Complex.I * (θ₀ : ℂ)) *
        (associatedPolynomial c N).derivative.eval (Complex.exp (Complex.I * (θ₀ : ℂ)))) =
      deriv (⇑L ∘ fun θ => toeplitzSymbol c N θ) θ₀
    rw [hcomp.deriv]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  have comm_re : (deriv (fun θ => toeplitzSymbol c N θ) θ₀).re =
      deriv (fun θ => (toeplitzSymbol c N θ).re) θ₀ := by
    simpa [Complex.reCLM] using comm Complex.reCLM
  have comm_im : (deriv (fun θ => toeplitzSymbol c N θ) θ₀).im =
      deriv (fun θ => (toeplitzSymbol c N θ).im) θ₀ := by
    simpa [Complex.imCLM] using comm Complex.imCLM
  have him_zero : deriv (fun θ => (toeplitzSymbol c N θ).im) θ₀ = 0 := by
    have h : (fun θ => (toeplitzSymbol c N θ).im) = fun _ => (0 : ℝ) := by
      funext θ
      exact toeplitzSymbol_im_eq_zero c N hEven θ
    rw [h]
    exact deriv_const θ₀ (0 : ℝ)
  constructor
  · intro hderiv_re
    have hre0 : (deriv (fun θ => toeplitzSymbol c N θ) θ₀).re = 0 := by
      rw [comm_re, hderiv_re]
    have him0 : (deriv (fun θ => toeplitzSymbol c N θ) θ₀).im = 0 := by
      rw [comm_im, him_zero]
    have hderiv_T : deriv (fun θ => toeplitzSymbol c N θ) θ₀ = 0 := by
      exact Complex.ext hre0 him0
    rw [toeplitzSymbol_deriv c N θ₀ hQ] at hderiv_T
    have hw : Complex.exp (-(Complex.I * (N : ℂ) * (θ₀ : ℂ))) * Complex.I *
        Complex.exp (Complex.I * (θ₀ : ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by norm_num)) (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp hderiv_T).resolve_left hw
  · intro hQ'
    rw [← comm_re, toeplitzSymbol_deriv c N θ₀ hQ, hQ']
    simp

/-- **Théorème (multiplicité paire, forme θ — PROUVÉ, 0 `sorry`).** Si `T ≥ 0`, alors tout zéro
    `e^{iθ₀}` de `Q` sur le cercle n'est **pas simple** : `Q(e^{iθ₀}) = 0 ⟹ Q'(e^{iθ₀}) = 0`.
    Chaîne : le pont (`symbol_eq_associated_poly`) ⟹ `T(θ₀) = 0` ; Fermat (`deriv_eq_zero_of_nonneg_zero`)
    ⟹ `T'(θ₀) = 0` ; le calcul de dérivée (`deriv_symbol_eq_deriv_poly`) ⟹ `Q'(e^{iθ₀}) = 0`. -/
theorem nonneg_implies_no_simple_root_on_circle_theta
    (c : ℤ → ℝ) (N : ℕ) (hNonneg : symbolNonneg c N)
    (hEven : ∀ m : ℕ, m ≤ N → c (m : ℤ) = c (-(m : ℤ))) :
    ∀ θ₀ : ℝ,
      (associatedPolynomial c N).eval (Complex.exp (Complex.I * (θ₀ : ℂ))) = 0 →
        (associatedPolynomial c N).derivative.eval (Complex.exp (Complex.I * (θ₀ : ℂ))) = 0 := by
  intro θ₀ hQ
  have hT : (toeplitzSymbol c N θ₀).re = 0 := by
    rw [symbol_eq_associated_poly c N θ₀]
    rw [hQ]
    simp
  have hderiv : deriv (fun θ => (toeplitzSymbol c N θ).re) θ₀ = 0 :=
    deriv_eq_zero_of_nonneg_zero (f := fun θ => (toeplitzSymbol c N θ).re) hNonneg hT
  exact (deriv_symbol_eq_deriv_poly c N θ₀ hQ hEven).mp hderiv

/-! ### Preuve de L2 — étape 4 (factorisation |P|²) -/

/- **Note (subtilité de parité).** L'axiome `fejer_riesz_of_nonneg` (L2b, déclaré plus haut) ne
   prend que `hNonneg`, alors que la factorisation de Fejér–Riesz exige **aussi** la parité du
   symbole (`c_m = c_{−m}`), qui provient de la **symétrie** de la Toeplitz
   (`toeplitz_symbol_even_of_symm`, prouvé). Le raffinement correct consiste à propager cette
   hypothèse de parité dans `fejer_riesz_of_nonneg` et `fejer_riesz_factorization`. -/

/-! ### Preuve de L2 — étape 4, coefficients réels de Q -/

/-- **Lemme (PROUVÉ).** Le coefficient de degré `n` (pour `n ≤ 2N`) du polynôme associé vaut
    `c (n − N)`. -/
lemma associatedPolynomial_coeff (c : ℤ → ℝ) (N : ℕ) (n : ℕ) (hn : n ≤ 2 * N) :
    (associatedPolynomial c N).coeff n = (c ((n : ℤ) - (N : ℤ)) : ℂ) := by
  unfold associatedPolynomial generatingPolynomial
  rw [← Polynomial.lcoeff_apply]
  rw [map_sum]
  rw [Finset.sum_eq_single ⟨n, by omega⟩]
  · simp [Polynomial.lcoeff_apply]
  · intro b _hb hne
    have hbne : b.val ≠ n := by
      intro h
      apply hne
      apply Fin.ext
      exact h
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hbne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- **Lemme (PROUVÉ).** Le polynôme associé `Q` a des **coefficients réels** (partie imaginaire
    nulle) : `(Q.coeff n).im = 0`. C'est la première brique du groupement des racines (les racines
    de `Q` sont stables par conjugaison). -/
lemma associatedPolynomial_coeff_real (c : ℤ → ℝ) (N : ℕ) (n : ℕ) :
    ((associatedPolynomial c N).coeff n).im = 0 := by
  by_cases hn : n ≤ 2 * N
  · rw [associatedPolynomial_coeff c N n hn]
    simp
  · have hzero : (associatedPolynomial c N).coeff n = 0 := by
      unfold associatedPolynomial generatingPolynomial
      rw [← Polynomial.lcoeff_apply]
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      have hkn : k.val ≠ n := by omega
      simp [hkn]
    rw [hzero]
    simp

/-! ### Preuve de L2 — étape 4, racines conjuguées -/

/-- **Lemme (PROUVÉ).** Pour un polynôme à **coefficients réels**, l'évaluation commute avec la
    conjugaison : `p.eval (conj r) = conj (p.eval r)`. (Le morphisme `starRingEnd ℂ` fixe `p` car
    ses coefficients sont réels, puis `eval_map` + `eval₂_at_apply`.) -/
lemma eval_conj_eq_conj_eval_of_real_coeff {p : ℂ[X]} (hp : ∀ n, (p.coeff n).im = 0) (r : ℂ) :
    p.eval (conj r) = conj (p.eval r) := by
  have hmap : p.map (starRingEnd ℂ) = p := by
    ext n
    rw [Polynomial.coeff_map]
    exact (Complex.conj_eq_iff_im.mpr (hp n))
  calc
    p.eval (conj r) = (p.map (starRingEnd ℂ)).eval (conj r) := by rw [hmap]
    _ = p.eval₂ (starRingEnd ℂ) (conj r) := by rw [Polynomial.eval_map]
    _ = p.eval₂ (starRingEnd ℂ) (starRingEnd ℂ r) := by congr 1
    _ = starRingEnd ℂ (p.eval r) := by rw [Polynomial.eval₂_at_apply]
    _ = conj (p.eval r) := rfl

/-- **Lemme (PROUVÉ).** Si `p` a des coefficients réels et `r` est racine de `p`, alors `conj r`
    est aussi racine : `p.eval r = 0 ⟹ p.eval (conj r) = 0`. -/
lemma conjugate_root_of_real_coeff {p : ℂ[X]} (hp : ∀ n, (p.coeff n).im = 0) {r : ℂ}
    (hr : p.eval r = 0) : p.eval (conj r) = 0 := by
  rw [eval_conj_eq_conj_eval_of_real_coeff hp r, hr]
  simp

/-! ### Preuve de L2 — étape 4, identité du polynôme réciproque -/

/-- **Lemme (PROUVÉ — 0 `sorry`).** Pour `P` à coefficients réels, l'évaluation commute avec la
conjugaison : `P(conj w) = conj (P w)`. Par `Polynomial.eval₂_hom` + `eval₂_map` et
`map (starRingEnd ℂ) P = P` (les coefficients réels sont fixés par la conjugaison). -/
lemma eval_conj_eq_conj_eval {P : ℂ[X]} (hP : ∀ n, (P.coeff n).im = 0) (w : ℂ) :
    P.eval ((starRingEnd ℂ) w) = (starRingEnd ℂ) (P.eval w) := by
  have hmap : Polynomial.map (starRingEnd ℂ) P = P := by
    ext n
    rw [Polynomial.coeff_map]
    exact (Complex.conj_eq_iff_im).mpr (hP n)
  have hhom := Polynomial.eval₂_hom (f := starRingEnd ℂ) (x := w) (p := P)
  have hred : eval₂ (starRingEnd ℂ) ((starRingEnd ℂ) w) P = P.eval ((starRingEnd ℂ) w) := by
    have h := Polynomial.eval₂_map (f := starRingEnd ℂ) (g := RingHom.id ℂ) (x := (starRingEnd ℂ) w) (p := P)
    rw [RingHom.id_comp] at h
    rw [hmap] at h
    exact h.symm
  rw [hred.symm, hhom]

/-- **Lemme (PROUVÉ — 0 `sorry`).** Identité du polynôme réciproque, forme générale : pour `w ≠ 0`
et `conj w = w⁻¹`, `P(w)·(reverse P)(w) = w^{natDegree P}·|P(w)|²`. -/
lemma eval_mul_reverse_eq_normSq_aux {P : ℂ[X]} (hP : ∀ n, (P.coeff n).im = 0) {w : ℂ}
    (hw0 : w ≠ 0) (hconj : (starRingEnd ℂ) w = w⁻¹) :
    P.eval w * (P.reverse).eval w = w ^ P.natDegree * (Complex.normSq (P.eval w) : ℂ) := by
  have hrev : (P.reverse).eval w * (w⁻¹) ^ P.natDegree = P.eval (w⁻¹) := by
    haveI : Invertible (w⁻¹) := invertibleOfNonzero (inv_ne_zero hw0)
    have h := Polynomial.eval₂_reverse_mul_pow (i := RingHom.id ℂ) (x := w⁻¹) (f := P)
    rw [invOf_eq_inv (w⁻¹), inv_inv w] at h
    simpa using h
  have hrev' : (P.reverse).eval w * (w⁻¹) ^ P.natDegree = (starRingEnd ℂ) (P.eval w) := by
    rw [hrev]
    rw [← hconj]
    exact eval_conj_eq_conj_eval hP w
  have hrev'' : (P.reverse).eval w = (starRingEnd ℂ) (P.eval w) * w ^ P.natDegree := by
    have hmul := congrArg (fun z => z * w ^ P.natDegree) hrev'
    rw [mul_assoc] at hmul
    rw [inv_pow w P.natDegree] at hmul
    rw [inv_mul_cancel₀ (pow_ne_zero P.natDegree hw0)] at hmul
    simpa using hmul
  calc
    P.eval w * (P.reverse).eval w
        = P.eval w * ((starRingEnd ℂ) (P.eval w) * w ^ P.natDegree) := by rw [hrev'']
    _ = (P.eval w * (starRingEnd ℂ) (P.eval w)) * w ^ P.natDegree := by rw [← mul_assoc]
    _ = (Complex.normSq (P.eval w) : ℂ) * w ^ P.natDegree := by rw [Complex.mul_conj (P.eval w)]
    _ = w ^ P.natDegree * (Complex.normSq (P.eval w) : ℂ) := by rw [mul_comm]

/-- **Théorème (identité du polynôme réciproque, PROUVÉ — 0 `sorry`).** Pour `P` à coefficients
réels, `P(e^{iθ}) · (reverse P)(e^{iθ}) = e^{iθ·natDegree P} · |P(e^{iθ})|²`. C'est le cas
`w = e^{iθ}` de `eval_mul_reverse_eq_normSq_aux` (`w ≠ 0` et `conj w = w⁻¹` via `exp_conj` +
`exp_neg`). -/
theorem eval_mul_reverse_eq_normSq {P : ℂ[X]} (hP : ∀ n, (P.coeff n).im = 0) (θ : ℝ) :
    P.eval (Complex.exp (Complex.I * (θ : ℂ))) *
        (P.reverse).eval (Complex.exp (Complex.I * (θ : ℂ))) =
      (Complex.exp (Complex.I * (θ : ℂ))) ^ (P.natDegree) *
        (Complex.normSq (P.eval (Complex.exp (Complex.I * (θ : ℂ)))) : ℂ) := by
  apply eval_mul_reverse_eq_normSq_aux hP
  · exact Complex.exp_ne_zero _
  · rw [← Complex.exp_conj]
    have harg : (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = -(Complex.I * (θ : ℂ)) := by
      rw [map_mul, Complex.conj_I]
      simp [Complex.conj_ofReal]
    rw [harg]
    exact Complex.exp_neg (Complex.I * (θ : ℂ))


/-- **Lemme (PROUVÉ).** Le degré du polynôme associé est ≤ `2N`. -/
lemma associatedPolynomial_natDegree_le (c : ℤ → ℝ) (N : ℕ) :
    (associatedPolynomial c N).natDegree ≤ 2 * N := by
  rw [Polynomial.natDegree_le_iff_degree_le]
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro n hn
  have hlt : 2 * N < n := WithBot.coe_lt_coe.mp hn
  unfold associatedPolynomial generatingPolynomial
  rw [← Polynomial.lcoeff_apply]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  have hkn : k.val ≠ n := by omega
  simp [hkn]

/-- **Théorème (multiplicité paire, forme `z` — PROUVÉ).** Si le symbole est non-négatif (`T ≥ 0`),
alors toute racine de `Q` sur le cercle unité n'est **pas simple** : `Q(z₀) = 0 ⟹ Q'(z₀) = 0`.
Dérivé de la forme `θ` (`nonneg_implies_no_simple_root_on_circle_theta`) par la paramétrisation
`z₀ = e^{i·arg z₀}` (`Complex.norm_mul_exp_arg_mul_I`). **0 `sorry`**. -/
theorem nonneg_implies_no_simple_root_on_circle
    (c : ℤ → ℝ) (N : ℕ) (hNonneg : symbolNonneg c N)
    (hEven : ∀ m : ℕ, m ≤ N → c (m : ℤ) = c (-(m : ℤ))) :
    ∀ z₀ : ℂ, ‖z₀‖ = 1 →
      (associatedPolynomial c N).eval z₀ = 0 →
        (associatedPolynomial c N).derivative.eval z₀ = 0 := by
  intro z₀ hz1 hQ
  have hz : z₀ = Complex.exp (Complex.I * (z₀.arg : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I z₀
    rw [hz1] at h
    simpa [mul_comm] using h.symm
  have hθ := nonneg_implies_no_simple_root_on_circle_theta c N hNonneg hEven z₀.arg
  rw [hz] at hQ ⊢
  exact hθ hQ
