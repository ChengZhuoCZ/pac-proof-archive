import AbsolutePaper.BoundedRisk

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem bounded_centered_exposure
    (Z : ℕ → Ω → ℝ) (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ j, m j ≤ mΩ) (hmono : Monotone m)
    (hzmeas : ∀ j, Measurable[m (j+1)] (Z j))
    (hZ : ∀ j, Integrable (Z j) μ)
    (B : ℝ≥0) (hB : 0 < B)
    (hbound : ∀ j, ∀ᵐ x ∂μ, -(B:ℝ) ≤ Z j x ∧ Z j x ≤ B)
    (n : ℕ) :
    HasSubgaussianMGF (fun x => ∑ j ∈ Finset.range n, (Z j x-(μ[Z j|m j]) x))
      ((n:ℝ≥0)*B^2) μ := by
  let Y (j : ℕ) (x : Ω) := Z j x-(μ[Z j|m j]) x
  have hYmeas (j : ℕ) : Measurable[m (j+1)] (Y j) :=
    (hzmeas j).sub (stronglyMeasurable_condExp.measurable.mono (hmono (Nat.le_succ j)) le_rfl)
  have hYe (j : ℕ) : ∀ᵐ x ∂μ, |Y j x| ≤ 2*(B:ℝ) := by
    have hc := condExp_range (hm j) (hZ j) (hbound j)
    filter_upwards [hbound j,hc] with x hx hc
    change |Z j x-(μ[Z j|m j]) x| ≤ _
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hc.1,hc.2]
  have hp (j : ℕ) : ∀ᵐ x ∂μ, |∑ i ∈ Finset.range j, Y i x| ≤ j*(2*(B:ℝ)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      filter_upwards [ih,hYe j] with x hx hy
      rw [Finset.sum_range_succ,Nat.cast_succ]
      exact (abs_add_le _ _).trans (by push_cast; linarith)
  have hpre (j : ℕ) : Measurable[m j] (fun x => ∑ i ∈ Finset.range j, Y i x) := by
    apply Finset.measurable_sum
    intro i hi
    exact (hYmeas i).mono (hmono (Nat.succ_le_iff.mpr (Finset.mem_range.mp hi))) le_rfl
  refine ⟨?_,?_⟩
  · intro t
    exact exp_mul_integrable_of_abs_bound ((hpre n).mono (hm n) le_rfl).aemeasurable (hp n) t
  · intro t
    have hpart (j : ℕ) : Integrable (fun x => Real.exp (t*∑ i ∈ Finset.range j,Y i x)) μ :=
      exp_mul_integrable_of_abs_bound ((hpre j).mono (hm j) le_rfl).aemeasurable (hp j) t
    have hsingle (j : ℕ) : Integrable (fun x => Real.exp (t*Y j x)) μ :=
      exp_mul_integrable_of_abs_bound ((hYmeas j).mono (hm (j+1)) le_rfl).aemeasurable (hYe j) t
    have hcond (j : ℕ) := conditional_hoeffding_symmetric_interval (hm j) (hZ j)
      (show 0 < (B:ℝ) from hB) (hbound j) t
    have h := exp_prefix_conditional_product Y m hm t (fun _ => (B:ℝ)^2*t^2/2)
      (fun j => ((hpre j).const_mul t).exp.stronglyMeasurable) hpart hsingle hcond n
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    unfold mgf
    push_cast
    convert h using 1
    ring

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.bounded_centered_exposure
