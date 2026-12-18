import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace AbsolutePAC.Risk
open scoped BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq J]

def observationFiber (obs : I → J) (j : J) : Finset I :=
  Finset.univ.filter (fun i => obs i = j)

noncomputable def fiberAverage (obs : I → J) (d : I → ℝ) (j : J) : ℝ :=
  (∑ i ∈ observationFiber obs j, d i) / (observationFiber obs j).card

theorem fiberAverage_sum (obs : I → J) (d : I → ℝ) (j : J) :
    (∑ _i ∈ observationFiber obs j, fiberAverage obs d j) =
      ∑ i ∈ observationFiber obs j, d i := by
  by_cases h : (observationFiber obs j).Nonempty
  · have hp : (0:ℝ) < (observationFiber obs j).card := by exact_mod_cast h.card_pos
    rw [Finset.sum_const,nsmul_eq_mul,fiberAverage]
    field_simp
  · have he : observationFiber obs j = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he]

/-- Replacing a function by its fiber arithmetic mean does not change
weighted sums where the weight depends only on the observation. -/
theorem fiberAverage_test [Fintype J] (obs : I → J) (d : I → ℝ) (w : J → ℝ) :
    (∑ i, w (obs i) * fiberAverage obs d (obs i)) = ∑ i, w (obs i) * d i := by
  classical
  have hm : ∀ i ∈ (Finset.univ : Finset I), obs i ∈ (Finset.univ : Finset J) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun i => w (obs i) * fiberAverage obs d (obs i)),
      ← Finset.sum_fiberwise_of_maps_to hm (fun i => w (obs i) * d i)]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ i ∈ observationFiber obs j, w (obs i) * fiberAverage obs d (obs i))
        = ∑ i ∈ observationFiber obs j, w j * fiberAverage obs d j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = w j * (∑ i ∈ observationFiber obs j, d i) := by
      rw [← Finset.mul_sum,fiberAverage_sum]
    _ = ∑ i ∈ observationFiber obs j, w (obs i) * d i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.fiberAverage_test
