import Mathlib.Probability.Moments.SubGaussian

namespace AbsolutePAC.Risk

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem subgaussian_dependent_add_same {X Y : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (hY : HasSubgaussianMGF Y c μ) :
    HasSubgaussianMGF (fun ω => X ω + Y ω) (4*c) μ := by
  have hyoung (t : ℝ) (ω : Ω) :
      Real.exp (t*(X ω+Y ω)) ≤
        (Real.exp ((2*t)*X ω)+Real.exp ((2*t)*Y ω))/2 := by
    have he : Real.exp (t*(X ω+Y ω)) = Real.exp (t*X ω)*Real.exp (t*Y ω) := by
      rw [mul_add,Real.exp_add]
    have hx : Real.exp ((2*t)*X ω) = Real.exp (t*X ω)^2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hy : Real.exp ((2*t)*Y ω) = Real.exp (t*Y ω)^2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [he,hx,hy]
    nlinarith [sq_nonneg (Real.exp (t*X ω)-Real.exp (t*Y ω))]
  have hdom (t : ℝ) : Integrable
      (fun ω => (Real.exp ((2*t)*X ω)+Real.exp ((2*t)*Y ω))/2) μ :=
    ((hX.integrable_exp_mul (2*t)).add (hY.integrable_exp_mul (2*t))).div_const 2
  have hint (t : ℝ) : Integrable (fun ω => Real.exp (t*(X ω+Y ω))) μ := by
    apply (hdom t).mono'
    · apply AEMeasurable.aestronglyMeasurable
      exact ((hX.aemeasurable.add hY.aemeasurable).const_mul t).exp
    · apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hyoung t ω
  refine ⟨hint,?_⟩
  intro t
  unfold mgf
  calc
    _ ≤ ∫ ω, (Real.exp ((2*t)*X ω)+Real.exp ((2*t)*Y ω))/2 ∂μ :=
      integral_mono (hint t) (hdom t) (hyoung t)
    _ = (mgf X μ (2*t)+mgf Y μ (2*t))/2 := by
      rw [integral_div]
      unfold mgf
      congr 1
      exact integral_add (hX.integrable_exp_mul (2*t)) (hY.integrable_exp_mul (2*t))
    _ ≤ Real.exp ((c:ℝ)*(2*t)^2/2) := by linarith [hX.mgf_le (2*t),hY.mgf_le (2*t)]
    _ = _ := by push_cast; congr 1; ring

theorem subgaussian_dominated_tail [IsFiniteMeasure μ] {X Y : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (hle : ∀ ω, Y ω ≤ X ω)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ Y ω} ≤ Real.exp (-r^2/(2*c)) := by
  have he : {ω | r ≤ Y ω} ⊆ {ω | r ≤ X ω} := fun ω h => h.trans (hle ω)
  exact (measureReal_mono he).trans (hX.measure_ge_le hr)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.subgaussian_dependent_add_same
#print axioms AbsolutePAC.Risk.subgaussian_dominated_tail
