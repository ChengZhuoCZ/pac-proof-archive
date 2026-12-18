import AbsolutePaper.ReverseWidth
import AbsolutePaper.FiniteConditional
import AbsolutePaper.MarkLibrary

namespace AbsolutePAC.Risk
open MeasureTheory
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def suffixObservation (s : Finset I) (π : Equiv.Perm I) : {i // i ∈ s} → I :=
  fun i => π i.val

theorem suffix_observation_fiber (s : Finset I) (π : Equiv.Perm I) :
    observationFiber (suffixObservation s) (suffixObservation s π) = suffixFiber s π := by
  classical
  ext τ
  simp only [observationFiber,suffixFiber,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun j => h j.val j.property⟩

theorem suffix_fiber_mean_next (s : Finset I) (π : Equiv.Perm I)
    {t : I} (ht : t ∉ s) (G : I → ℝ) (D : Equiv.Perm I → ℝ)
    (hD : ∀ τ ∈ suffixFiber s π, D τ = G (τ t)) :
    fiberAverage (suffixObservation s) D (suffixObservation s π) =
      (∑ i ∈ remaining s π,G i)/(remaining s π).card := by
  classical
  rw [fiberAverage,suffix_observation_fiber]
  conv_lhs =>
    arg 1
    rw [Finset.sum_congr rfl hD]
  exact uniform_next_given_suffix s π ht G

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Once the candidate query is fixed, reading the appropriate bank slot incurs exactly
the original uniform-seed mean, with no factor depending on the number of slots. -/
theorem integrate_mark_slot (i : J) (d : V → ℝ) :
    (∫ row : J→V, d (row i) ∂(Measure.pi fun _ : J => uniformFinite V)) =
      (∑ u : V,d u)/Fintype.card V := by
  have hm := mark_library_eval (uniformFinite V) i
  have hA : AEStronglyMeasurable d (Measure.map (fun row : J→V => row i)
      (Measure.pi fun _ : J => uniformFinite V)) :=
    (measurable_of_countable d).aestronglyMeasurable
  calc
    _ = ∫ u, d u ∂Measure.map (fun row : J→V => row i)
        (Measure.pi fun _ : J => uniformFinite V) :=
      (integral_map hm.measurable.aemeasurable hA).symm
    _ = _ := by rw [hm.map_eq,integral_uniformFinite]

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.suffix_fiber_mean_next
#print axioms AbsolutePAC.Risk.integrate_mark_slot
