import AbsolutePaper.RiskLearnerCore

namespace AbsolutePAC.Risk
open MeasureTheory
open scoped BigOperators
variable {F X : Type*} [Nonempty F] [MeasurableSpace X]

private theorem measurable_prefix_mean_abstract {n : ℕ}
    (φ : (j : Fin (n+1)) → ((Fin j.val→X×ℝ)×X) → ℝ)
    (hφ : ∀ j, Measurable (φ j)) :
    Measurable (fun w : ((Fin n→X×ℝ)×X) =>
      (∑ j : Fin (n+1), φ j (takePrefix w.1 j,w.2))/((n:ℝ)+1)) := by
  have haux (j : Fin (n+1)) :
      Measurable (fun w : ((Fin n→X×ℝ)×X) => (takePrefix w.1 j,w.2)) :=
    ((measurable_takePrefix j).comp measurable_fst).prodMk measurable_snd
  exact (Finset.measurable_sum Finset.univ (fun j _ => (hφ j).comp (haux j))).div_const _

theorem measurable_randomizedLearner {n : ℕ} (f : F→X→ℝ)
    (hm : ∀ k, Measurable (empiricalData (m:=k) f)) (R : ℝ) (s : PrefixSeeds n) :
    Measurable (fun w : ((Fin n→X×ℝ)×X) => randomizedLearner f R s w.1 w.2) := by
  unfold randomizedLearner
  exact measurable_prefix_mean_abstract
    (fun j w => prefixSeedPrediction f R (s j) w.1 w.2)
    (fun j => measurable_prefixSeedPrediction f (hm (j.val+1)) R (s j))

theorem measurable_deterministicLearner {n : ℕ} (f : F→X→ℝ)
    (hm : ∀ k, Measurable (empiricalData (m:=k) f)) (R : ℝ) :
    Measurable (fun w : ((Fin n→X×ℝ)×X) => deterministicLearner f R w.1 w.2) := by
  unfold deterministicLearner
  exact measurable_prefix_mean_abstract
    (fun j w => prefixMeanPrediction f R w.1 w.2)
    (fun j => measurable_prefixMeanPrediction f (hm (j.val+1)) R)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.measurable_randomizedLearner
#print axioms AbsolutePAC.Risk.measurable_deterministicLearner
