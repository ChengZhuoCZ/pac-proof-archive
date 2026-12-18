import AbsolutePaper.UniformFinite
import Mathlib.Data.Fintype.Pi
import AbsolutePaper.MarkLibrary
import Mathlib.Data.ENNReal.BigOperators

namespace AbsolutePAC.Risk
open MeasureTheory Set
open scoped BigOperators ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I→Type*}
  [∀ i,Fintype (V i)] [∀ i,Nonempty (V i)]
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)]

theorem uniform_product :
    (Measure.pi fun i : I => uniformFinite (V i)) = uniformFinite (∀ i : I,V i) := by
  classical
  apply Measure.ext_of_singleton
  intro v
  have he : ({v} : Set (∀ i,V i)) = Set.univ.pi (fun i => ({v i} : Set (V i))) := by
    ext w
    simp only [Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies]
    exact ⟨fun h i => congrFun h i,fun h => funext h⟩
  conv_lhs => rw [he,Measure.pi_pi]
  simp only [uniformFinite,Measure.smul_apply,smul_eq_mul,Measure.count_singleton,mul_one]
  rw [Fintype.card_pi,Nat.cast_prod,ENNReal.prod_inv_distrib]
  intro i hi j hj hij
  right
  simp

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.uniform_product
