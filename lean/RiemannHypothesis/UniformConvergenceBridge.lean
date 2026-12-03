/-
# UniformConvergenceBridge.lean — Stage 4 : bornes uniformes → convergence uniforme

Brique générique de l'assemblage `TendstoUniformlyOn` (Stage 4 du plan
`theta_hat_converges_Xi`) : si `‖f n x − g x‖ ≤ ε n` uniformément sur `K`
(éventuellement en `n`) et `ε n → 0`, alors `f → g` uniformément sur `K`.

C'est le maillon « une borne uniforme tendant vers 0 donne la convergence
uniforme » — standard, prouvé ici sans axiome (0 `sorry`), greffé sur
`Metric.tendstoUniformlyOn_iff`.
-/
import Mathlib

open Filter Set
open scoped Topology

namespace UniformConvergenceBridge

/-- **Théorème (borne uniforme → convergence uniforme, PROUVÉ — 0 `sorry`).**
Si `dist (f n x) (g x) ≤ ε n` pour tout `x ∈ K` (éventuellement en `n`) et
`ε n → 0` le long de `l`, alors `f → g` uniformément sur `K`. -/
theorem tendstoUniformlyOn_of_eventual_dist_le
    {α : Type*} {l : Filter α}
    {f : α → ℂ → ℂ} {g : ℂ → ℂ} {K : Set ℂ} {ε : α → ℝ}
    (hε : Tendsto ε l (nhds 0))
    (hbound : ∀ᶠ n in l, ∀ z ∈ K, dist (f n z) (g z) ≤ ε n) :
    TendstoUniformlyOn f g l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hεδ : ∀ᶠ n in l, ε n < δ := hε.eventually (Iio_mem_nhds hδ)
  filter_upwards [hbound, hεδ] with n hnbound hnε
  intro z hz
  simpa [dist_comm] using (lt_of_le_of_lt (hnbound z hz) hnε)

end UniformConvergenceBridge
