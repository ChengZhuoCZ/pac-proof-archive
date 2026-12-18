import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Partial

open scoped BigOperators

theorem dyadic_entropy_cost (j d : ℕ) :
    let η : ℝ := (1/2)^j
    ((1-Real.log (η/2))/Real.log (4/3)) * (d:ℝ) * Real.log (4/η)
      ≤ (d:ℝ) * ((j:ℝ)+2)^2 / Real.log (4/3) := by
  let b : ℝ := Real.log 2
  have hb : 0 ≤ b := Real.log_nonneg (by norm_num)
  have hb1 : b ≤ 1 := by
    dsimp [b]
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
  have hden : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  change ((1-Real.log ((1/2:ℝ)^j/2))/Real.log (4/3)) * (d:ℝ) *
    Real.log (4/(1/2:ℝ)^j) ≤ _
  rw [Real.log_div (pow_ne_zero _ (by norm_num)) (by norm_num),
    Real.log_div (by norm_num) (pow_ne_zero _ (by norm_num)), Real.log_pow]
  have h₂ : Real.log (1/2 : ℝ) = -b := by rw [one_div,Real.log_inv]
  have h₄ : Real.log (4 : ℝ) = 2*b := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num [b]
  rw [h₂,h₄]
  change ((1-((j:ℝ)*(-b)-b))/Real.log (4/3)) * (d:ℝ) * (2*b-(j:ℝ)*(-b)) ≤ _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hden).2
  have h1 : 1-((j:ℝ)*(-b)-b) ≤ (j:ℝ)+2 := by nlinarith
  have h2 : 2*b-(j:ℝ)*(-b) ≤ (j:ℝ)+2 := by nlinarith
  have h1pos : 0 ≤ 1-((j:ℝ)*(-b)-b) := by nlinarith
  have h2pos : 0 ≤ 2*b-(j:ℝ)*(-b) := by nlinarith
  have hm := mul_le_mul h1 h2 h2pos (by positivity : 0 ≤ (j:ℝ)+2)
  have hm' := mul_le_mul_of_nonneg_left hm hd
  nlinarith only [hm']

theorem entropy_budget_total (j : ℕ) :
    ∑ k ∈ Finset.range j, ((k:ℝ)+3)^2 ≤ ((j:ℝ)+2)^3 := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range j) :
      ((k:ℝ)+3)^2 ≤ ((j:ℝ)+2)^2 := by
    have hcast : (k:ℝ)+1 ≤ j := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h := Finset.sum_le_sum hterm
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have hpos : 0 ≤ ((j:ℝ)+2)^2 := sq_nonneg _
  nlinarith only [h,hpos]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.dyadic_entropy_cost
#print axioms AbsolutePAC.Partial.entropy_budget_total
