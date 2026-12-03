import Mathlib
import RiemannHypothesis.Basic

open scoped ENNReal
open MeasureTheory Set Filter

-- General reindexing lemma for a.e. statements under `x ↦ -x`.
lemma ae_neg {P : ℝ → Prop} (h : ∀ᵐ x ∂ (volume : Measure ℝ), P x) :
    ∀ᵐ x ∂ (volume : Measure ℝ), P (-x) := by
  have hmap : ∀ᵐ y ∂ Measure.map (Neg.neg : ℝ → ℝ) (volume : Measure ℝ), P y := by
    rw [Measure.map_neg_eq_self]; exact h
  exact (ae_map_iff measurable_neg.aemeasurable).mp hmap

-- Test 2: L2even add_mem' reindexing proof
noncomputable def L2even_test : Subspace ℝ (Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)) where
  carrier := { f | ∀ᵐ x ∂ (volume : Measure ℝ), (f : ℝ → ℝ) (-x) = (f : ℝ → ℝ) x }
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    filter_upwards with x
    simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have ha' := ae_neg ha
    have hb' := ae_neg hb
    have hadd := ae_neg (Lp.coeFn_add a b)
    filter_upwards [ha', hb', hadd] with x hax hbx haddx
    rw [haddx, hax, hbx]
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have ha' := ae_neg ha
    have hsmul := ae_neg (Lp.coeFn_smul c a)
    filter_upwards [ha', hsmul] with x hax hsax
    rw [hsax, hax]


-- Test 1: measure negation invariance
example : MeasureTheory.Measure.map (fun x : ℝ => -x) (volume : Measure ℝ) = volume :=
  MeasureTheory.Measure.map_neg_eq_self volume

-- Test 2: L2even add_mem' reindexing proof
noncomputable def L2even_test : Subspace ℝ (Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)) where
  carrier := { f | ∀ᵐ x ∂ (volume : Measure ℝ), (f : ℝ → ℝ) (-x) = (f : ℝ → ℝ) x }
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    filter_upwards with x
    simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have key : ∀ᵐ x ∂ (volume : Measure ℝ),
        (a : ℝ → ℝ) (-x) = (a : ℝ → ℝ) x ∧ (b : ℝ → ℝ) (-x) = (b : ℝ → ℝ) x :=
      ha.and hb
    -- reindex the a.e. statement from `x` to `-x` along `Neg.neg`
    have key' : ∀ᵐ x ∂ (volume : Measure ℝ),
        (a : ℝ → ℝ) x = (a : ℝ → ℝ) (-x) ∧ (b : ℝ → ℝ) x = (b : ℝ → ℝ) (-x) := by
      have hmap : ∀ᵐ y ∂ MeasureTheory.Measure.map (Neg.neg : ℝ → ℝ) (volume : Measure ℝ),
          (a : ℝ → ℝ) y = (a : ℝ → ℝ) (-y) ∧ (b : ℝ → ℝ) y = (b : ℝ → ℝ) (-y) := by
        rw [MeasureTheory.Measure.map_neg_eq_self]
        filter_upwards [key] with x hx
        exact ⟨hx.1.symm, hx.2.symm⟩
      rwa [ae_map_iff measurable_neg.aemeasurable] at hmap
    -- the addition law, reindexed at `-x`
    have hadd : ∀ᵐ x ∂ (volume : Measure ℝ),
        (a + b : Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)) (-x) = (a : ℝ → ℝ) (-x) + (b : ℝ → ℝ) (-x) := by
      have hmap : ∀ᵐ y ∂ MeasureTheory.Measure.map (Neg.neg : ℝ → ℝ) (volume : Measure ℝ),
          (a + b : Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)) y = (a : ℝ → ℝ) y + (b : ℝ → ℝ) y :=
        (Lp.coeFn_add a b).filter_mono (le_of_eq MeasureTheory.Measure.map_neg_eq_self)
      rwa [ae_map_iff measurable_neg.aemeasurable] at hmap
    filter_upwards [key', hadd] with x hx hab
    rw [hab, hx.1, hx.2]
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have key' : ∀ᵐ x ∂ (volume : Measure ℝ), (a : ℝ → ℝ) x = (a : ℝ → ℝ) (-x) := by
      have hmap : ∀ᵐ y ∂ MeasureTheory.Measure.map (Neg.neg : ℝ → ℝ) (volume : Measure ℝ),
          (a : ℝ → ℝ) y = (a : ℝ → ℝ) (-y) := by
        rw [MeasureTheory.Measure.map_neg_eq_self]
        filter_upwards [ha] with x hx
        exact hx.symm
      rwa [ae_map_iff measurable_neg.aemeasurable] at hmap
    have hsmul : ∀ᵐ x ∂ (volume : Measure ℝ),
        (c • a : Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)) (-x) = c * (a : ℝ → ℝ) (-x) := by
      have hmap : ∀ᵐ y ∂ MeasureTheory.Measure.map (Neg.neg : ℝ → ℝ) (volume : Measure ℝ),
          (c • a : Lp ℝ (2 : ℝ≥0∞) (volume : Measure ℝ)) y = c * (a : ℝ → ℝ) y :=
        (Lp.coeFn_smul c a).filter_mono (le_of_eq MeasureTheory.Measure.map_neg_eq_self)
      rwa [ae_map_iff measurable_neg.aemeasurable] at hmap
    filter_upwards [key', hsmul] with x hx hsa
    rw [hsa, hx]

