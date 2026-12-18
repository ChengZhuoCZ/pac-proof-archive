import AbsolutePaper.UniformFinite

namespace AbsolutePAC.Risk
open MeasureTheory Set
open scoped ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace J] [MeasurableSingletonClass J]

theorem uniformFinite_congr (e : I ≃ J) :
    MeasurePreserving e (uniformFinite I) (uniformFinite J) := by
  have he : Measurable e := measurable_of_countable e
  refine ⟨he,?_⟩
  ext S hS
  rw [Measure.map_apply he hS]
  simp only [uniformFinite,Measure.smul_apply,smul_eq_mul,
    Measure.count_apply (he hS),Measure.count_apply hS]
  rw [Fintype.card_congr e, Set.encard_preimage_of_injective_subset_range e.injective
    (by rw [e.surjective.range_eq]; exact subset_univ _)]

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.uniformFinite_congr
