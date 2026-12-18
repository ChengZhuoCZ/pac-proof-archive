import BlockSwitch
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace CriticalEntropy

/-- Exponential weighting of a finite external cover, for an arbitrary finite sampling
space (which need not sample its images injectively). -/
theorem coverCount_exp {ι : Type*} [Fintype ι] {n k : ℕ}
    {V : Set (Fin n → ℝ)} {r L B : ℝ} (hL : 0 ≤ L)
    (x : ι → Fin n → ℝ) (hx : ∀ i, x i ∈ V)
    (h : Covers V r k false)
    (hB : ∀ y, (∑ i, Real.exp (-L * sqEuclidean (x i) y)) ≤ B) :
    (Fintype.card ι : ℝ) * Real.exp (-L * ((n:ℝ)*r^2)) ≤ (k:ℝ)*B := by
  classical
  obtain ⟨z,hz⟩ := h
  have HH (i : ι) : Real.exp (-L * ((n:ℝ)*r^2)) ≤
      ∑ j : Fin k, Real.exp (-L * sqEuclidean (x i) (z j)) := by
    obtain ⟨j,hj⟩ := hz (x i) (hx i)
    change sqEuclidean (x i) (z j) ≤ _ at hj
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hj (neg_nonpos.mpr hL))).trans
      (Finset.single_le_sum (fun j _ => (Real.exp_pos (-L * sqEuclidean (x i) (z j))).le) (Finset.mem_univ j))
  calc
    _ = ∑ _ : ι, Real.exp (-L * ((n:ℝ)*r^2)) := by simp
    _ ≤ ∑ i : ι, ∑ j : Fin k, Real.exp (-L * sqEuclidean (x i) (z j)) :=
      Finset.sum_le_sum (fun i _ => HH i)
    _ = ∑ j : Fin k, ∑ i : ι, Real.exp (-L * sqEuclidean (x i) (z j)) := Finset.sum_comm
    _ ≤ ∑ _ : Fin k, B := Finset.sum_le_sum (fun j _ => hB (z j))
    _ = _ := by simp

#print axioms coverCount_exp
end CriticalEntropy
