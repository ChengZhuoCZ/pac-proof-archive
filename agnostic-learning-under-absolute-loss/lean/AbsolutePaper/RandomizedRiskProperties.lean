import AbsolutePaper.RandomizedTrainingMeasurable
import AbsolutePaper.PopulationRisk

namespace AbsolutePAC.Risk
open MeasureTheory

variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}
attribute [local irreducible] randomizedLearner populationRisk

theorem measurable_randomizedLearner_fixed (f : F→X→ℝ)
    (hm : ∀ k, Measurable (empiricalData (m:=k) f)) (R : ℝ)
    (s : PrefixSeeds n) (z : Fin n→X×ℝ) :
    Measurable (fun x : X => randomizedLearner f R s z x) := by
  have he : Measurable (fun x : X => (z,x)) := measurable_const.prodMk measurable_id
  simpa only [Function.comp_apply] using (measurable_randomizedLearner f hm R s).comp he

theorem randomizedRisk_bounded (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ k, Measurable (empiricalData (m:=k) f)) {R : ℝ}
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R) (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-R) R)
    (s : PrefixSeeds n) (z : Fin n→X×ℝ) :
    populationRisk P (randomizedLearner f R s z) ∈ Set.Icc 0 (2*R) :=
  populationRisk_range P (measurable_randomizedLearner_fixed f hm R s z)
    (randomizedLearner_bounded f hf s z) hY

variable [MeasurableSpace (Fin (n+1))] [MeasurableSingletonClass (Fin (n+1))]
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))] [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]

theorem measurable_randomizedRisk (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ k, Measurable (empiricalData (m:=k) f)) (R : ℝ) :
    Measurable (fun w : (PrefixSeeds n)×(Fin n→X×ℝ) =>
      populationRisk P (randomizedLearner f R w.1 w.2)) := by
  let p (z : ((PrefixSeeds n)×(Fin n→X×ℝ))×X) := randomizedLearner f R z.1.1 z.1.2 z.2
  have hp : Measurable p := measurable_randomized_training (n:=n) f hm R
  exact measurable_populationRisk P p hp

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.measurable_randomizedLearner_fixed
#print axioms AbsolutePAC.Risk.randomizedRisk_bounded
#print axioms AbsolutePAC.Risk.measurable_randomizedRisk
