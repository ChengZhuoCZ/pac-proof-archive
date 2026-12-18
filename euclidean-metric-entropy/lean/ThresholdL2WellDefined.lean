import GridMeasure

open MeasureTheory
namespace CriticalEntropy

theorem threshold_blockL2_integrable {d : ℕ} {f : ThresholdDomain d → ℝ}
    (hf : f ∈ thresholdClass d) (i : Fin d) :
    Integrable (fun x => f (i,x)) intervalLaw ∧ Integrable (fun x => (f (i,x))^2) intervalLaw := by
  have hmF : Measurable (fun x : IntervalPoint => f (i,x)) :=
    hf.1.comp (measurable_const.prodMk measurable_id)
  constructor
  · apply (integrable_const (1:ℝ)).mono' hmF.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(hf.2.1 (i,x)).1.1.le,(hf.2.1 (i,x)).1.2.le⟩
  · apply (integrable_const (1:ℝ)).mono' (hmF.pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    obtain ⟨h₁,h₂⟩ := (hf.2.1 (i,x)).1
    nlinarith [mul_nonneg (show 0 ≤ 1+f (i,x) by linarith) (sub_nonneg.mpr h₂.le)]

#print axioms threshold_blockL2_integrable
end CriticalEntropy
