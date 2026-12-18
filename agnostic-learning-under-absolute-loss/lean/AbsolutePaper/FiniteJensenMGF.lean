import AbsolutePaper.UniformFinite
import AbsolutePaper.RiskJensen
import Mathlib.Probability.Moments.Basic

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {U T : Type*} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
  [MeasurableSpace T]

theorem mgf_le_of_finite_mean (Q : Measure T) [IsProbabilityMeasure Q]
    (A : T→ℝ) (B : U×T→ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hA : Integrable (fun z => Real.exp (u*A z)) Q)
    (hB : Integrable (fun p => Real.exp (u*B p)) ((uniformFinite U).prod Q))
    (h : ∀ z, A z ≤ (∑ s : U,B (s,z))/Fintype.card U) :
    mgf A Q u ≤ mgf B ((uniformFinite U).prod Q) u := by
  have hj (z : T) : Real.exp (u*A z) ≤ ∫ s, Real.exp (u*B (s,z)) ∂uniformFinite U := by
    rw [integral_uniformFinite]
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h z) hu)).trans ?_
    rw [← mul_div_assoc,Finset.mul_sum]
    exact exp_finite_average _
  have hprod : Integrable (fun z => ∫ s, Real.exp (u*B (s,z)) ∂uniformFinite U) Q :=
    hB.integral_prod_right
  unfold mgf
  exact (integral_mono hA hprod hj).trans_eq (integral_prod_symm _ hB).symm

theorem finite_average_affine (q : U → ℝ) (c d : ℝ) :
    (∑ u, (c*q u-d))/Fintype.card U =
      c*((∑ u,q u)/Fintype.card U)-d := by
  have h : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  <;> ring

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.mgf_le_of_finite_mean
#print axioms AbsolutePAC.Risk.finite_average_affine
