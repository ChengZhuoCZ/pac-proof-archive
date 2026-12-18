import Mathlib.MeasureTheory.Constructions.Pi

namespace AbsolutePAC.Risk
open MeasureTheory Set
variable {A X Y : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_finite_side (f : A×X→Y) (hf : ∀ a, Measurable (fun x => f (a,x))) :
    Measurable f := by
  intro S hS
  have he : f ⁻¹' S = ⋃ a : A, ({a}:Set A) ×ˢ ((fun x => f (a,x)) ⁻¹' S) := by
    ext w
    simp only [mem_preimage,mem_iUnion,mem_prod,mem_singleton_iff]
    refine ⟨fun h => ⟨w.1,rfl,h⟩, ?_⟩
    rintro ⟨a,ha,h⟩
    change f (w.1,w.2) ∈ S
    rw [ha]
    exact h
  rw [he]
  exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (hf a hS)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.measurable_finite_side
