import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Partial

open scoped BigOperators

theorem optimized_entropy_cell {A B M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ lambda : ℝ, 0 < lambda → lambda*M ≤ A+lambda^2*B/2) :
    M ≤ Real.sqrt (2*A*B) := by
  by_cases hM : M ≤ 0
  · exact hM.trans (Real.sqrt_nonneg _)
  have hM' : 0 < M := lt_of_not_ge hM
  by_cases hB' : B = 0
  · subst B
    have hlambda : 0 < (A+1)/M := div_pos (by linarith) hM'
    have hc := h _ hlambda
    rw [div_mul_cancel₀ _ hM'.ne'] at hc
    linarith
  · have hb : 0 < B := lt_of_le_of_ne hB (Ne.symm hB')
    have hs := h (M/B) (div_pos hM' hb)
    have hs' := mul_le_mul_of_nonneg_right hs hB
    have h₁ : M/B*M*B = M^2 := by field_simp <;> ring
    have h₂ : (A+(M/B)^2*B/2)*B = A*B+M^2/2 := by
      field_simp
      <;> ring
    rw [h₁,h₂] at hs'
    exact Real.le_sqrt_of_sq_le (by linarith)

theorem weighted_entropy_cells {J : Type*} [Fintype J]
    (p A B M : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (h : ∀ j, ∀ lambda : ℝ, 0 < lambda → lambda*M j ≤ A j+lambda^2*B j/2) :
    (∑ j, p j*M j) ≤
      Real.sqrt (2*(∑ j, p j*A j)*(∑ j, p j*B j)) := by
  let f (j : J) := Real.sqrt (2*p j*A j)
  let g (j : J) := Real.sqrt (p j*B j)
  have he (j : J) : f j * g j = p j * Real.sqrt (2*A j*B j) := by
    unfold f g
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) (hp j)) (hA j))]
    rw [show 2*p j*A j*(p j*B j) = (p j)^2*(2*A j*B j) by ring]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hp j)]
  have hc : (∑ j, f j*g j) ^ 2 ≤ (2*(∑ j, p j*A j))*(∑ j, p j*B j) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hf (j : J) : f j ^ 2 = 2 * (p j*A j) := by
      unfold f
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (hp j)) (hA j))]
      ring
    have hg (j : J) : g j ^ 2 = p j*B j :=
      Real.sq_sqrt (mul_nonneg (hp j) (hB j))
    simpa only [hf,hg,←Finset.mul_sum] using hh
  calc
    _ ≤ ∑ j, p j * Real.sqrt (2*A j*B j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (optimized_entropy_cell (hA j) (hB j) (h j)) (hp j)
    _ = ∑ j, f j*g j := Finset.sum_congr rfl (fun j _ => (he j).symm)
    _ ≤ _ := Real.le_sqrt_of_sq_le (by simpa [mul_assoc] using hc)

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.optimized_entropy_cell
#print axioms AbsolutePAC.Partial.weighted_entropy_cells
