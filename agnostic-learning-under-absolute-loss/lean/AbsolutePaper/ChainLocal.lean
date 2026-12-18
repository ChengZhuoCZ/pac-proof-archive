import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Partial

def realSign (s : Bool) : ℝ := if s then 1 else -1

noncomputable def score (s : Bool) (u : Option Bool) : ℝ :=
  if u = some s then 1 else -1

def freeze (s : Bool) (w : ℝ) : ℝ := realSign s * (1-4*w)

theorem freeze_pointwise_major (s σ : Bool) {w : ℝ} (hw : 0 ≤ w) :
    score σ (some s) - realSign σ * freeze s w ≤ 4*w := by
  cases s <;> cases σ <;> simp [score,realSign,freeze] <;> linarith

theorem freeze_pointwise_minor (s σ : Bool) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    score σ (some (!s)) - realSign σ * freeze s w ≤ 2 := by
  cases s <;> cases σ <;> simp [score,realSign,freeze] <;> linarith

theorem freeze_pointwise_undef (s σ : Bool) {w : ℝ} (hw' : w ≤ 1/4) :
    score σ none - realSign σ * freeze s w ≤ -4*w := by
  cases s <;> cases σ <;> simp [score,realSign,freeze] <;> linarith

theorem active_pointwise_major (s σ : Bool) :
    score σ (some s) - realSign σ * realSign s ≤ 0 := by
  cases s <;> cases σ <;> simp [score,realSign] <;> norm_num

theorem active_pointwise_minor (s σ : Bool) :
    score σ (some (!s)) - realSign σ * realSign s ≤ 2 := by
  cases s <;> cases σ <;> simp [score,realSign] <;> norm_num

theorem active_pointwise_undef (s σ : Bool) :
    score σ none - realSign σ * realSign s ≤ 0 := by
  cases s <;> cases σ <;> simp [score,realSign] <;> norm_num

theorem freeze_conditioned_error {r w : ℝ} (hr : r ≤ 1/4) (hw : 0 ≤ w) :
    4*w*r + 2*w - 4*w*(1-r) ≤ 0 := by
  have h := mul_nonpos_of_nonpos_of_nonneg (show 8*r-2 ≤ 0 by linarith) hw
  nlinarith only [h]

theorem keep_active_sq_increment (s t : Bool) {w : ℝ} (hw : 0 ≤ w)
    (h : s ≠ t → 1/8 ≤ w) : (realSign t - realSign s)^2 ≤ 32*w := by
  cases s <;> cases t <;> simp [realSign] at h ⊢ <;> linarith

theorem freeze_sq_increment (s : Bool) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (freeze s w - realSign s)^2 ≤ 32*w := by
  have h := mul_le_mul_of_nonneg_left hw' hw
  cases s <;> simp [freeze,realSign] <;> nlinarith only [h,hw]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.freeze_conditioned_error
#print axioms AbsolutePAC.Partial.keep_active_sq_increment
#print axioms AbsolutePAC.Partial.freeze_sq_increment
