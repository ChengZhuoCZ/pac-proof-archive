import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fintype.Perm

namespace AbsolutePAC.Risk
open MeasureTheory

variable {I Z : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Z]

theorem iid_coordinate_permutation (P : Measure Z) [IsProbabilityMeasure P]
    (π : Equiv.Perm I) :
    MeasurePreserving (fun z : I→Z => z ∘ π)
      (Measure.pi (fun _ : I => P)) (Measure.pi (fun _ : I => P)) := by
  have h := measurePreserving_piCongrLeft (fun _ : I => P) π.symm
  have he : (MeasurableEquiv.piCongrLeft (fun _ : I => Z) π.symm : (I→Z)→(I→Z)) =
      fun z => z ∘ π := by
    funext z i
    simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,Function.comp_def]
  rwa [he] at h

theorem iid_random_permutation (P : Measure Z) [IsProbabilityMeasure P]
    [MeasurableSpace (Equiv.Perm I)] [MeasurableSingletonClass (Equiv.Perm I)]
    (Q : Measure (Equiv.Perm I)) [IsProbabilityMeasure Q] :
    MeasurePreserving (fun w : (Equiv.Perm I) × (I→Z) => (w.1,w.2 ∘ w.1))
      (Q.prod (Measure.pi fun _ : I => P)) (Q.prod (Measure.pi fun _ : I => P)) := by
  apply MeasurePreserving.skew_product (f:=id) (g:=fun π z => z ∘ π) (MeasurePreserving.id Q)
  · apply measurable_pi_lambda
    intro i
    intro S hS
    have he : (fun w : (Equiv.Perm I) × (I→Z) => (w.2 ∘ w.1) i) ⁻¹' S =
        ⋃ π : Equiv.Perm I, ({π} : Set (Equiv.Perm I)) ×ˢ ((fun z : I→Z => z (π i)) ⁻¹' S) := by
      ext w
      constructor
      · intro hw
        exact Set.mem_iUnion.mpr ⟨w.1,rfl,hw⟩
      · intro hw
        obtain ⟨π,hπ,hz⟩ := Set.mem_iUnion.mp hw
        have he : w.1 = π := hπ
        change w.2 (w.1 i) ∈ S
        rwa [he]
    change MeasurableSet ((fun w : (Equiv.Perm I) × (I→Z) => (w.2 ∘ w.1) i) ⁻¹' S)
    rw [he]
    exact MeasurableSet.iUnion fun π =>
      (measurableSet_singleton π).prod (measurable_pi_apply (π i) hS)
  · exact ae_of_all _ (fun π => (iid_coordinate_permutation P π).map_eq)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.iid_random_permutation
