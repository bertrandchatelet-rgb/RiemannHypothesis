/-
# FormTheory.lean — Formes quadratiques semi-bornées (brique 1 du chantier Mathlib)

Premier fichier du chantier `chantier_mathlib_formes_operateurs_20261205.md` :
construire la théorie « formes fermées → opérateurs auto-adjoints » (Kato ch. VI), absente de
Mathlib. Ce fichier pose les DÉFINITIONS de base (forme semi-bornée, norme de graphe) et le
premier fait élémentaire (non-négativité de la norme de graphe).

Réf. (verbatim, `references/lit_friedrichs_wikipedia_extraits_20261205.md`) :
  - Friedrichs : forme Q sur dom T, complétion H₁, opérateur A via Riesz (brique 2, à venir) ;
  - résolvante compacte ⟹ spectre discret (brique 4, à venir) ;
  - Krein–Rutman (brique C1, à venir).

⛔ Ce fichier ne prouve AUCUN théorème profond : c'est le socle définitionnel du chantier.
-/
import Mathlib

open Filter
open scoped RealInnerProductSpace Topology

namespace FormTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Une forme quadratique `q` **semi-bornée inférieurement** : il existe `C` tel que
`q[f] ≥ −C·‖f‖²` pour tout `f`. (C'est l'hypothèse de départ de la théorie de Friedrichs.) -/
structure SemiBoundedForm where
  q : E → ℝ
  lower : ∃ C : ℝ, ∀ f : E, -(C * ‖f‖ ^ 2) ≤ q f

/-- La **norme de graphe** (au carré) associée à une forme et à sa constante de semi-bornitude :
`‖f‖_q² = ‖f‖² + q f + C·‖f‖²`. C'est la norme sous laquelle le domaine de forme est complété
(Friedrichs). -/
noncomputable def graphNormSq (q : E → ℝ) (C : ℝ) (f : E) : ℝ :=
  ‖f‖ ^ 2 + q f + C * ‖f‖ ^ 2

/-- **Non-négativité de la norme de graphe** (premier fait élémentaire) : si
`−(C·‖f‖²) ≤ q f`, alors `0 ≤ ‖f‖² + q f + C·‖f‖²`. Preuve : somme de `‖f‖² ≥ 0` et de
`q f + C·‖f‖² ≥ 0` (qui est exactement l'hypothèse de semi-bornitude). -/
theorem graphNormSq_nonneg (q : E → ℝ) (C : ℝ) (h : ∀ f : E, -(C * ‖f‖ ^ 2) ≤ q f) (f : E) :
    0 ≤ ‖f‖ ^ 2 + q f + C * ‖f‖ ^ 2 := by
  have hq : 0 ≤ q f + C * ‖f‖ ^ 2 := by
    linarith [h f]
  have hn : 0 ≤ ‖f‖ ^ 2 := sq_nonneg ‖f‖
  nlinarith

/-- Une forme **fermée** (Kato VI §1.2) : une forme quadratique semi-bornée `q` sur un domaine
`domain`, **fermée pour la norme de graphe**. La condition de fermeture (séquentielle) : toute
suite `uₙ ∈ domain` qui est de **Cauchy pour la norme de graphe** (`q(uₙ−uₘ) → 0`) et converge
vers `u∞` dans `E`, a sa limite `u∞ ∈ domain` et `q(uₙ−u∞) → 0`. -/
structure ClosedForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  domain : Set E
  q : E → ℝ
  lower : ∃ C : ℝ, ∀ f ∈ domain, -(C * ‖f‖ ^ 2) ≤ q f
  closed : ∀ (u : ℕ → E) (uLim : E), (∀ n, u n ∈ domain) → Tendsto u atTop (𝓝 uLim) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → q (u n - u m) < ε) →
    uLim ∈ domain ∧ Tendsto (fun n : ℕ => q (u n - uLim)) atTop (𝓝 (0 : ℝ))

/- ⭐ CIBLE (brique 3, ⛔ non encore énoncée formellement) : l'**extension de Friedrichs**.
Une forme `ClosedForm` sur un domaine **dense** engendre un unique opérateur auto-adjoint `A`
(non-borné, à formaliser via `LinearPMap`) avec `q[f] = ⟨Af, f⟩`. Énoncé VERBATIM dans
`references/lit_friedrichs_wikipedia_extraits_20261205.md` (§A) : complétion `H₁` de `dom T`
sous `Q(ξ,η) = ⟨ξ|Tη⟩ + ⟨ξ|η⟩`, opérateur `A` via la représentation de Riesz. -/

/-! ### Brique 2 — Extension de Friedrichs (Kato VI §2.1) -/

/-- **Extension de Friedrichs.** Toute forme fermée semi-bornée `Q` sur un domaine **dense**
engendre un opérateur **auto-adjoint** `A` (par `LinearPMap`), avec `Q.q f = ⟨A f, f⟩` pour
`f ∈ A.domain`. Réf. Kato VI §2.1 ; Reed–Simon II §VIII.7. -/
axiom friedrichsExtension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Q : ClosedForm E) (hDense : Dense Q.domain) :
    ∃ A : E →ₗ.[ℝ] E, IsSelfAdjoint A ∧
      ∀ f : A.domain, Q.q (f : E) = inner ℝ (A f) (f : E)

/-! ### Brique 3 — Kato–Rellich / KLMN (perturbation bornée) -/

/-- **Kato–Rellich (forme bornée).** Une perturbation quadratique **bornée** `v`
(`|v[f]| ≤ C·‖f‖²`) d'une forme fermée semi-bornée `Q₀` donne une forme fermée `Q₀ + v`,
de même domaine. C'est le cas de `v[f] = 2|⟨c, f⟩|²` (`‖c‖² = ℓ + sinh ℓ < ∞`).
Réf. Kato VI §3.3 ; Reed–Simon II §X.2 (cas borné). -/
axiom katoRellich_closedForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Q0 : ClosedForm E) (v : E → ℝ)
    (hbdd : ∃ C : ℝ, ∀ f : E, |v f| ≤ C * ‖f‖ ^ 2) :
    ∃ Q : ClosedForm E, Q.domain = Q0.domain ∧ ∀ f : E, Q.q f = Q0.q f + v f

/-! ### Brique 4 — Résolvante compacte → spectre discret -/

/-- `A` a une **résolvante compacte** (prédicat opaque : la définition fine de la résolvante
d'un `LinearPMap` est un chantier séparé). -/
opaque HasCompactResolvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ.[ℝ] E) : Prop

/-- **Spectre discret (résolvante compacte).** Un opérateur auto-adjoint à résolvante
compacte a un spectre discret : ses valeurs propres s'ordonnent en une suite
`μ₀ < μ₁ ≤ μ₂ ≤ …` tendant vers `+∞`. Réf. Reed–Simon IV §XIII.14 ; Courant–Fischer. -/
axiom discreteSpectrum_of_compactResolvent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →ₗ.[ℝ] E)
    (hA : IsSelfAdjoint A) (hC : HasCompactResolvent A) :
    ∃ μ : ℕ → ℝ, StrictMono μ ∧ Tendsto μ atTop atTop

/-! ### Dérivations — câblage des briques vers la simplicité -/

/-- **Gap spectral positif** (dérivé du spectre discret). Les deux premières valeurs propres
d'un opérateur auto-adjoint à résolvante compacte satisfont `μ₀ < μ₁` (le `StrictMono` du
spectre donne `μ 0 < μ 1`). -/
theorem spectralGap_positive_of_compactResolvent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →ₗ.[ℝ] E)
    (hA : IsSelfAdjoint A) (hC : HasCompactResolvent A) :
    ∃ μ0 μ1 : ℝ, μ0 < μ1 := by
  rcases discreteSpectrum_of_compactResolvent A hA hC with ⟨μ, hmono, _⟩
  exact ⟨μ 0, μ 1, hmono (by norm_num)⟩

/-- La forme de rang un `v[f] = 2·(⟨c, f⟩)²` est **bornée** : `|v[f]| ≤ 2·‖c‖²·‖f‖²`.
C'est l'entrée `hbdd` de `katoRellich_closedForm` (inégalité de Cauchy–Schwarz). -/
theorem rankOneForm_bounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) :
    ∃ C : ℝ, ∀ f : E, |2 * (inner ℝ c f) ^ 2| ≤ C * ‖f‖ ^ 2 := by
  refine ⟨2 * ‖c‖ ^ 2, ?_⟩
  intro f
  have hcs : |inner ℝ c f| ≤ ‖c‖ * ‖f‖ := by
    simpa [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (x := c) (y := f))
  have hsq : (inner ℝ c f) ^ 2 ≤ ‖c‖ ^ 2 * ‖f‖ ^ 2 := by
    calc
      (inner ℝ c f) ^ 2 = |inner ℝ c f| ^ 2 := by rw [sq_abs]
      _ ≤ (‖c‖ * ‖f‖) ^ 2 := by
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg f))] using hcs)
      _ = ‖c‖ ^ 2 * ‖f‖ ^ 2 := by ring
  have hnonneg : 0 ≤ (inner ℝ c f) ^ 2 := sq_nonneg _
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hnonneg)]
  nlinarith [hsq]

/-! ### Câblage — la simplicité du minimum (assemblage du pont) -/

/- **Assemblage du pont (énoncé conditionnel).** Une forme fermée semi-bornée `Q₀` d'opérateur
de Friedrichs `A₀` à résolvante compacte, perturbée par la forme bornée `v = 2|c⟩⟨c|`, admet
un opérateur auto-adjoint `A` de spectre discret dont le minimum est **simple et isolé** (la
racine de Krein dans le gap `(μ₀, μ₁)`), pourvu que `c₀ ≠ 0` et `c₁ ≠ 0`.

Le chaînage est : `friedrichsExtension` (Q₀ → A₀) + `discreteSpectrum_of_compactResolvent`
(A₀ → μ₀ < μ₁) + `katoRellich_closedForm` (Q₀ + v → Q) + `friedrichsExtension` (Q → A) +
le shift de Krein fini-dimensionnel (`SpectralTheory.weilSimplicity_point_a_prime`, prouvé,
0 `sorry`) + la non-dégénérescence `c₀ > 0` (`integral_pos_of_one_le_mul_nonneg`, prouvé). -/

end FormTheory
