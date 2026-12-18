import AbsolutePaper.ProductConditional

namespace AbsolutePAC.Risk
open MeasureTheory Set
open scoped BigOperators ENNReal

variable {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]

noncomputable def uniformFinite (I : Type*) [Fintype I] [MeasurableSpace I] : Measure I :=
  (Fintype.card I : ℝ≥0∞)⁻¹ • Measure.count

instance uniformFinite_probability : IsProbabilityMeasure (uniformFinite I) := by
  constructor
  have hp : (Fintype.card I : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [uniformFinite,Measure.count_univ,hp,ENNReal.inv_mul_cancel]

theorem integral_uniformFinite (d : I → ℝ) :
    (∫ i, d i ∂uniformFinite I) = (∑ i, d i) / Fintype.card I := by
  simp [uniformFinite, integral_smul_measure, div_eq_inv_mul]

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.integral_uniformFinite
#print axioms AbsolutePAC.Risk.uniformFinite_probability
