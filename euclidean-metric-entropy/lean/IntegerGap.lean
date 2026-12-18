import Reduction

open scoped BigOperators
namespace CriticalEntropy

def gap (k y : ℤ) : ℝ := ((y:ℝ)-k)*((y:ℝ)-k-1)

theorem gap_nonneg (k y : ℤ) : 0 ≤ gap k y := by
  unfold gap
  obtain h | h := le_or_gt y k
  · have h' : (y:ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hs : k+1 ≤ y := by omega
    have h' : (k:ℝ)+1 ≤ y := by exact_mod_cast hs
    exact mul_nonneg (by linarith) (by linarith)

theorem gap_eq_zero_iff (k y : ℤ) : gap k y = 0 ↔ y = k ∨ y = k+1 := by
  rw [gap, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left
      exact_mod_cast (sub_eq_zero.mp h)
    · right
      have hh : (y:ℝ) = (k:ℝ)+1 := by linarith
      exact_mod_cast hh
  · rintro (rfl | rfl) <;> push_cast <;> ring_nf <;> simp

theorem gap_eq_sq (k y : ℤ) : gap k y = ((y:ℝ)-(k+1/2:ℝ))^2-1/4 := by
  unfold gap
  ring

theorem finite_mean_gap_identity {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (x : ι → ℤ) (k : ℤ) (hw : ∑ i, w i = 1) :
    (∑ i, w i * gap k (x i)) =
      (∑ i, w i * ((x i:ℝ)-(∑ j, w j*(x j:ℝ)))^2) - 1/4 +
        ((∑ j, w j*(x j:ℝ))-(k+1/2:ℝ))^2 := by
  let z := ∑ j, w j*(x j:ℝ)
  change (∑ i, w i * gap k (x i)) =
    (∑ i, w i * ((x i:ℝ)-z)^2) - 1/4 + (z-(k+1/2:ℝ))^2
  have hexp : ∀ i, w i * gap k (x i) = w i * ((x i:ℝ)-z)^2 +
      2*(z-(k+1/2:ℝ)) * (w i*(x i:ℝ)) +
      (((z-(k+1/2:ℝ))^2 - 1/4)-2*(z-(k+1/2:ℝ))*z)*w i := by
    intro i
    rw [gap_eq_sq]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw]
  change _ + 2*(z-(k+1/2:ℝ))*z + _ =
    _ - 1/4 + (z-(k+1/2:ℝ))^2
  ring

#print axioms gap_nonneg
#print axioms gap_eq_zero_iff
#print axioms finite_mean_gap_identity
end CriticalEntropy
