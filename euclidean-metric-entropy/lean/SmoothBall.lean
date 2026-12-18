import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CriticalEntropy

noncomputable def smoothBall (S τ z : ℝ) : ℝ :=
  max 0 (1 - (max 0 (z-S))/τ)

theorem smoothBall_nonneg (S τ z : ℝ) : 0 ≤ smoothBall S τ z :=
  le_max_left _ _

theorem smoothBall_eq_one {S τ z : ℝ} (h : z ≤ S) :
    smoothBall S τ z = 1 := by
  unfold smoothBall
  rw [max_eq_left (sub_nonpos.mpr h)]
  simp

theorem smoothBall_pos_imp {S τ z : ℝ} (hτ : 0 < τ) (hp : 0 < smoothBall S τ z) :
    z < S + τ := by
  by_contra! hn
  have hz : 0 ≤ z-S := by linarith
  unfold smoothBall at hp
  rw [max_eq_right hz, max_eq_left] at hp
  · exact lt_irrefl _ hp
  · have : 1 ≤ (z-S)/τ := (le_div_iff₀ hτ).mpr (by linarith)
    linarith

private theorem positivePart_bound (u v : ℝ) :
    |max 0 u - max 0 v| ≤ |u-v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (sub_nonneg.mpr (hv.trans hu))]
    simp only [sub_zero, abs_of_nonneg hu]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (sub_nonpos.mpr (hu.trans hv))]
    simp only [zero_sub, abs_neg, abs_of_nonneg hv]
    linarith
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
    exact abs_nonneg _

theorem smoothBall_lip {S τ : ℝ} (hτ : 0 < τ) (u v : ℝ) :
    |smoothBall S τ u - smoothBall S τ v| ≤ τ⁻¹ * |u-v| := by
  unfold smoothBall
  refine (positivePart_bound _ _).trans ?_
  have he : 1-max 0 (u-S)/τ - (1-max 0 (v-S)/τ) =
      -(max 0 (u-S) - max 0 (v-S))/τ := by ring
  rw [he, abs_div, abs_neg, abs_of_pos hτ, div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hτ.le)
  convert positivePart_bound (u-S) (v-S) using 2 <;> ring

#print axioms smoothBall_eq_one
#print axioms smoothBall_pos_imp
#print axioms smoothBall_lip
end CriticalEntropy
