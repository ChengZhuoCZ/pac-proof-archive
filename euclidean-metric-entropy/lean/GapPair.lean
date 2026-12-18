import FiniteLaw

open scoped BigOperators
namespace CriticalEntropy

def farPair (x y : ℤ) : ℝ :=
  if 2 ≤ |x-y| then ((x:ℝ)-y)^2 else 0

theorem farPair_nonneg (x y : ℤ) : 0 ≤ farPair x y := by
  unfold farPair
  split <;> positivity

theorem abs_int_to_real (x : ℤ) : ((|x|:ℤ):ℝ) = |(x:ℝ)| := by exact Int.cast_abs

theorem farPair_sub_one (x y : ℤ) : ((x:ℝ)-y)^2-1 ≤ farPair x y := by
  by_cases h : 2 ≤ |x-y|
  · simp [farPair, h]
  · have h₁ : |x-y| ≤ 1 := by omega
    have h₂ : ((|x-y|:ℤ):ℝ) ≤ 1 := by exact_mod_cast h₁
    rw [abs_int_to_real, Int.cast_sub] at h₂
    have hh := abs_le.mp h₂
    rw [farPair, if_neg h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (show 0 ≤ 1+((x:ℝ)-y) by linarith [hh.1])]

def leftTail (k y : ℤ) : ℝ := max 0 ((k:ℝ)-y)
def rightTail (k y : ℤ) : ℝ := max 0 ((y:ℝ)-k)

theorem tail_diff (k y : ℤ) : rightTail k y-leftTail k y = (y:ℝ)-k := by
  unfold rightTail leftTail
  rcases le_total (y:ℝ) k with h | h
  · rw [max_eq_left (by linarith : (y:ℝ)-k ≤ 0), max_eq_right (by linarith : 0 ≤ (k:ℝ)-y)]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ (y:ℝ)-k), max_eq_left (by linarith : (k:ℝ)-y ≤ 0)]
    ring

theorem farPair_cross (k x y : ℤ) : 4*leftTail k x*rightTail k y ≤ farPair x y := by
  unfold leftTail rightTail
  by_cases hx : 0 < (k:ℝ)-x
  · by_cases hy : 0 < (y:ℝ)-k
    · have hx' : x < k := by exact_mod_cast (sub_pos.mp hx)
      have hy' : k < y := by exact_mod_cast (sub_pos.mp hy)
      have hf : 2 ≤ |x-y| := by
        rw [abs_of_nonpos (by omega : x-y ≤ 0)]
        omega
      rw [max_eq_right hx.le,max_eq_right hy.le,farPair,if_pos hf]
      nlinarith [sq_nonneg (((k:ℝ)-x)-((y:ℝ)-k))]
    · rw [max_eq_left (le_of_not_gt hy),mul_zero]
      exact farPair_nonneg _ _
  · rw [max_eq_left (le_of_not_gt hx),mul_zero,zero_mul]
    exact farPair_nonneg _ _

theorem farPair_comm (x y : ℤ) : farPair x y = farPair y x := by
  unfold farPair
  rw [abs_sub_comm x y, show ((x:ℝ)-y)^2 = ((y:ℝ)-x)^2 by ring]

theorem finite_crossing_left {ι : Type*} [Fintype ι] (P : FiniteLaw ι) (x : ι → ℤ) (k : ℤ) :
    4*(P.E (fun i => leftTail k (x i)))*
      (P.E (fun i => leftTail k (x i))+P.E (fun i => (x i:ℝ))-k) ≤
      P.E₂ (fun i j => farPair (x i) (x j)) := by
  have hr := congrArg P.E (show (fun i => rightTail k (x i)-leftTail k (x i)) =
    (fun i => (x i:ℝ)-(k:ℝ)) by funext i; exact tail_diff _ _)
  rw [P.E_sub,P.E_sub,P.E_const] at hr
  have hR : P.E (fun i => rightTail k (x i)) =
      P.E (fun i => leftTail k (x i))+P.E (fun i => (x i:ℝ))-k := by linarith
  have h := P.E₂_mono (fun i j => farPair_cross k (x i) (x j))
  rw [P.E₂_mul,P.E_smul,hR] at h
  exact h

theorem finite_crossing_right {ι : Type*} [Fintype ι] (P : FiniteLaw ι) (x : ι → ℤ) (k : ℤ) :
    4*(P.E (fun i => rightTail k (x i)))*
      (P.E (fun i => rightTail k (x i))+k-P.E (fun i => (x i:ℝ))) ≤
      P.E₂ (fun i j => farPair (x i) (x j)) := by
  have hr := congrArg P.E (show (fun i => rightTail k (x i)-leftTail k (x i)) =
    (fun i => (x i:ℝ)-(k:ℝ)) by funext i; exact tail_diff _ _)
  rw [P.E_sub,P.E_sub,P.E_const] at hr
  have hL : P.E (fun i => leftTail k (x i)) =
      P.E (fun i => rightTail k (x i))+k-P.E (fun i => (x i:ℝ)) := by linarith
  have hp (i j) : rightTail k (x i)*(4*leftTail k (x j)) ≤ farPair (x i) (x j) := by
    rw [farPair_comm]
    linarith only [farPair_cross k (x j) (x i)]
  have h := P.E₂_mono hp
  rw [P.E₂_mul,P.E_smul,hL] at h
  linarith

#print axioms finite_crossing_left
#print axioms finite_crossing_right
end CriticalEntropy
