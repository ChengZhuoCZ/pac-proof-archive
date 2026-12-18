import AbsolutePaper.ChainLocal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sum_sign_cosh (x : ℝ) :
    (∑ b : Bool, Real.exp (realSign b*x)) = 2 * Real.cosh x := by
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp only [realSign,if_true,if_false,Bool.false_eq_true,one_mul,neg_mul]
  ring

theorem sign_exp_sum (z : I → ℝ) :
    (∑ σ : I → Bool, Real.exp (∑ i, realSign (σ i)*z i)) =
      ∏ i, (2 * Real.cosh (z i)) := by
  simp_rw [Real.exp_sum]
  have he := Finset.sum_prod_piFinset (ι := I) (Finset.univ : Finset Bool)
    (fun i b => Real.exp (realSign b*z i))
  simpa only [Fintype.piFinset_univ,sum_sign_cosh] using he

theorem sign_exp_average_le (z : I → ℝ) :
    (∑ σ : I → Bool, Real.exp (∑ i, realSign (σ i)*z i)) /
      Fintype.card (I → Bool) ≤ Real.exp ((∑ i, (z i)^2)/2) := by
  rw [sign_exp_sum]
  have hn : 0 < (Fintype.card (I → Bool) : ℝ) := by
    letI : Nonempty (I → Bool) := ⟨fun _ => false⟩
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ ∏ i, (2 * Real.exp ((z i)^2/2)) := by
      apply Finset.prod_le_prod
      · intro i _
        exact mul_nonneg (by norm_num) (Real.cosh_pos _).le
      · intro i _
        exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by norm_num)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div]
      simp [Finset.prod_const, Fintype.card_fun, mul_comm]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.sign_exp_average_le
