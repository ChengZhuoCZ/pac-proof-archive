import AbsolutePaper.DeterministicJensen
import AbsolutePaper.DeterministicSeedMean
import AbsolutePaper.RandomizedTransfer
import AbsolutePaper.UniformProduct

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}
  [MeasurableSpace (Fin (n+1))] [MeasurableSingletonClass (Fin (n+1))]
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))]
  [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]

/-- Original deterministic learner; loss and exponential Jensen are applied in that order
on the finite genuine seed law, and no learner randomness remains in the conclusion. -/
theorem deterministic_population_mgf (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ m, Measurable (empiricalData (m:=m) f)) (R : ℝ≥0) (hR : 0 < R)
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-(R:ℝ)) R) (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-(R:ℝ)) R)
    {a : ℝ} (ha : 0 < a) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1) → X, ¬ Threshold.ListFatShatters f xs a)
    (g : F) (hg : Measurable (f g)) {u : ℝ} (hu : 0 ≤ u) :
    mgf (fun w : Fin n→X×ℝ => ((n+1:ℕ):ℝ)*
      (populationRisk P (deterministicLearner f R w)-populationRisk P (f g))-
        ∑ k ∈ Finset.range (n+1),paperBudget R a d k)
      (Measure.pi (fun _ : Fin n => P)) u ≤ Real.exp (8*((n+1:ℕ):ℝ)*(R:ℝ)^2*u^2) := by
  exact (deterministic_mgf_le_randomized P f hm R hf hY g hg _ hu).trans
    (randomized_population_mgf P f hm R hR hf hY ha d hfat g hg hu)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.deterministic_population_mgf
