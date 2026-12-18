import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Partial

open scoped BigOperators

theorem remove_geometric_error {T B C : ℝ} (hB : 0 ≤ B)
    (h : ∀ J : ℕ, T ≤ C+B*(1/2:ℝ)^J) : T ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  by_cases hb : B = 0
  · have hh := h 0
    rw [hb,zero_mul,add_zero] at hh
    linarith
  · have hb' : 0 < B := lt_of_le_of_ne hB (Ne.symm hb)
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hb')
      (show (1/2:ℝ) < 1 by norm_num)
    have hh := (lt_div_iff₀ hb').mp hn
    linarith [h n]

theorem polynomialGeometric_summable {q : ℝ} (hq : ‖q‖ < 1) :
    Summable (fun j : ℕ => ((j:ℝ)+3)^2 * q^j) := by
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hq
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq
  have h₀ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0 hq
  convert (h₂.add (h₁.mul_left 6)).add (h₀.mul_left 9) using 1
  funext j
  simp only [Pi.add_apply,pow_one,pow_zero,one_mul]
  ring

theorem finite_chain_limit {T B D q : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hq : 0 ≤ q) (hqlt : q < 1)
    (h : ∀ J : ℕ, T ≤ B*(1/2:ℝ)^J +
      D * ∑ j ∈ Finset.range J, ((j:ℝ)+3)^2 * q^j) :
    T ≤ D * ∑' j : ℕ, ((j:ℝ)+3)^2 * q^j := by
  have hs := polynomialGeometric_summable (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hq])
  apply remove_geometric_error hB
  intro J
  have hf := (hs.sum_le_tsum (Finset.range J)
    (fun j _ => mul_nonneg (sq_nonneg _) (pow_nonneg hq _)))
  have hg := mul_le_mul_of_nonneg_left hf hD
  linarith [h J]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.finite_chain_limit
