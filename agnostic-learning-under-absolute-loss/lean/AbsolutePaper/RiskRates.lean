import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Risk
open scoped BigOperators

theorem inverse_sqrt_step (k : ℕ) :
    1 / Real.sqrt ((k:ℝ)+1) ≤ 2*(Real.sqrt ((k:ℝ)+1)-Real.sqrt (k:ℝ)) := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hk' : 0 < (k:ℝ)+1 := by linarith
  have hS := Real.sqrt_le_sqrt (show (k:ℝ) ≤ (k:ℝ)+1 by linarith)
  have hm := mul_le_mul_of_nonneg_left
    (show Real.sqrt ((k:ℝ)+1)+Real.sqrt (k:ℝ) ≤ 2*Real.sqrt ((k:ℝ)+1) by linarith)
    (sub_nonneg.mpr hS)
  have he : (Real.sqrt ((k:ℝ)+1)-Real.sqrt (k:ℝ)) *
      (Real.sqrt ((k:ℝ)+1)+Real.sqrt (k:ℝ)) = 1 := by
    nlinarith only [Real.sq_sqrt hk,Real.sq_sqrt hk'.le]
  rw [he] at hm
  exact (div_le_iff₀ (Real.sqrt_pos.2 hk')).2 (by nlinarith only [hm])

theorem inverse_sqrt_prefix (n : ℕ) :
    (∑ k ∈ Finset.range n, 1 / Real.sqrt ((k:ℝ)+1)) ≤ 2*Real.sqrt (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith [inverse_sqrt_step n]

theorem exponential_tail_radius {δ R N : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 < R) (hN : 0 < N) :
    Real.exp (-(N*(4*R*Real.sqrt (2*Real.log (1/δ)/N))^2)/(32*R^2)) = δ := by
  have hl : 0 ≤ Real.log (1/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ'))
  have hs : 0 ≤ 2*Real.log (1/δ)/N := div_nonneg (mul_nonneg (by norm_num) hl) hN.le
  have he : -(N*(4*R*Real.sqrt (2*Real.log (1/δ)/N))^2)/(32*R^2) = Real.log δ := by
    rw [mul_pow,Real.sq_sqrt hs,one_div,Real.log_inv]
    field_simp
    ring
  rw [he,Real.exp_log hδ]

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.inverse_sqrt_prefix
#print axioms AbsolutePAC.Risk.exponential_tail_radius
