import AbsolutePaper.RandomizedTrainingMeasurable
import AbsolutePaper.BankExponential
import AbsolutePaper.ArrivalLaw

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
attribute [local irreducible] bankAverage randomizedLearner populationRisk
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}
  [MeasurableSpace (Fin (n+1))] [MeasurableSingletonClass (Fin (n+1))]
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))]
  [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]

theorem randomized_population_mgf (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ m, Measurable (empiricalData (m:=m) f)) (R : ℝ≥0) (hR : 0 < R)
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-(R:ℝ)) R) (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-(R:ℝ)) R)
    {a : ℝ} (ha : 0 < a) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1) → X, ¬ Threshold.ListFatShatters f xs a)
    (g : F) (hg : Measurable (f g)) {u : ℝ} (hu : 0 ≤ u) :
    mgf (fun w : (PrefixSeeds n)×(Fin n→X×ℝ) => ((n+1:ℕ):ℝ)*
      (populationRisk P (randomizedLearner f R w.1 w.2)-populationRisk P (f g))-
        ∑ k ∈ Finset.range (n+1),paperBudget R a d k) (randomizedLearnerLaw P) u ≤
      Real.exp (8*((n+1:ℕ):ℝ)*(R:ℝ)^2*u^2) := by
  let A (w : (PrefixSeeds n)×(Fin n→X×ℝ)) :=
    ((n+1:ℕ):ℝ)*(populationRisk P (randomizedLearner f R w.1 w.2)-populationRisk P (f g))-
      ∑ k ∈ Finset.range (n+1),paperBudget R a d k
  let p (w : ((PrefixSeeds n)×(Fin n→X×ℝ))×X) := randomizedLearner f R w.1.1 w.1.2 w.2
  have hp : Measurable p := measurable_randomized_training (n:=n) f hm R
  have hr := measurable_populationRisk P p hp
  have hA : Measurable A :=
    ((hr.sub_const (populationRisk P (f g))).const_mul ((n+1:ℕ):ℝ)).sub_const _
  have hmp := measurePreserving_actualTraining (n:=n) P
  have hx : AEStronglyMeasurable (fun w => Real.exp (u*A w))
      (Measure.map actualTraining (bankSampleLaw (n:=n) P)) :=
    (hA.const_mul u).exp.aestronglyMeasurable
  have hmap := mgf_map hmp.measurable.aemeasurable hx
  rw [hmp.map_eq] at hmap
  have hscore : A ∘ actualTraining =
      (fun w : BankSample (n+1) X => ((n+1:ℕ):ℝ)*
          (populationRisk P (bankAverage f R w)-populationRisk P (f g))-
          ∑ k ∈ Finset.range (n+1),paperBudget R a d k) := by
    funext w
    have h := funext (bankAverage_actual f R w)
    change ((n+1:ℕ):ℝ)*
      (populationRisk P (randomizedLearner f R (actualTraining w).1 (actualTraining w).2) -
        populationRisk P (f g)) - (∑ k ∈ Finset.range (n+1),paperBudget R a d k) = _
    rw [← h]
  change mgf A (randomizedLearnerLaw P) u ≤ _
  rw [hmap,hscore]
  exact bank_population_mgf (n:=n) P f hm R hR hf hY ha d hfat g hg hu

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.randomized_population_mgf
