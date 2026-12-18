import AbsolutePaper.OriginalTrainingLaw
import AbsolutePaper.RiskBounds
import AbsolutePaper.UniformProduct

namespace AbsolutePAC.Risk
open MeasureTheory
open scoped BigOperators NNReal
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}
  [MeasurableSpace (Fin (n+1))] [MeasurableSingletonClass (Fin (n+1))]
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))]
  [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]

theorem prefixSeedLaw_apply_t (t : Fin (n+1)) :
    MeasurePreserving (fun u : PrefixSeeds n => u t) prefixSeedLaw (uniformFinite (Seed (t.val+1))) := by
  have h := measurePreserving_piFinSuccAbove (fun i : Fin (n+1) => uniformFinite (Seed (i.val+1))) t
  have hh : MeasurePreserving
      (Prod.fst : (Seed (t.val+1) × (∀ j : Fin n, Seed ((t.succAbove j).val+1))) → _)
      ((uniformFinite (Seed (t.val+1))).prod
        (Measure.pi fun j : Fin n => uniformFinite (Seed ((t.succAbove j).val+1))))
      (uniformFinite (Seed (t.val+1))) := ⟨measurable_fst,by simp⟩
  exact hh.comp h

theorem deterministicLearner_is_seed_mean (f : F→X→ℝ) {R : ℝ}
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R) (z : Fin n→X×ℝ) (x : X) :
    deterministicLearner f R z x =
      (∑ u : PrefixSeeds n,randomizedLearner f R u z x)/Fintype.card (PrefixSeeds n) := by
  have hc : prefixSeedLaw (n:=n) = uniformFinite (PrefixSeeds n) := uniform_product
  rw [← integral_uniformFinite,← hc]
  unfold randomizedLearner deterministicLearner
  rw [integral_div,integral_finset_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro t _
    let h (u : Seed (t.val+1)) := prefixSeedPrediction f R u (takePrefix z t) x
    have ht := prefixSeedLaw_apply_t t
    have hm : Measurable h := measurable_of_countable _
    rw [← integral_map ht.measurable.aemeasurable hm.aestronglyMeasurable,
      ht.map_eq,integral_uniformFinite]
    rfl
  · intro t _
    let h (u : PrefixSeeds n) := prefixSeedPrediction f R (u t) (takePrefix z t) x
    have hm : Measurable h := measurable_of_countable _
    exact (integrable_const R).mono' hm.aestronglyMeasurable (ae_of_all _ fun v =>
      abs_le.mpr (prefixSeedPrediction_bounded f hf (v t) (takePrefix z t) x))

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.prefixSeedLaw_apply_t
#print axioms AbsolutePAC.Risk.deterministicLearner_is_seed_mean
