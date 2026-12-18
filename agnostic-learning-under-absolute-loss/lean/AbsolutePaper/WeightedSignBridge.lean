import AbsolutePaper.WeightedExperiments

open scoped BigOperators
namespace AbsolutePAC.Lower

theorem signWeights_expect {I : Type*} [Fintype I] [DecidableEq I] (b : I → ℝ)
    (hb : ∀ i, |b i| ≤ 1) (f : (I → Bool) → ℝ) :
    (signWeights b hb).expect f = signExpectation b f := by
  unfold Weights.expect signWeights signExpectation
  refine Finset.sum_congr (by ext; simp) ?_
  intro s _
  rfl

theorem signWeights_probability {I : Type*} [Fintype I] [DecidableEq I] (b : I → ℝ)
    (hb : ∀ i, |b i| ≤ 1) (E : (I → Bool) → Prop) :
    (signWeights b hb).expect (fun s => indicatorBool (E s)) = signProbability b E := by
  rw [signWeights_expect]
  rfl

#print axioms signWeights_expect
#print axioms signWeights_probability
end AbsolutePAC.Lower
