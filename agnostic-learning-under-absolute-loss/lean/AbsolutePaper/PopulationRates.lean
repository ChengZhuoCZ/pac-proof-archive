import AbsolutePaper.PopulationConclusion

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable def localRiskBudget (a R C : ℝ) (d k : ℕ) : ℝ :=
  a + C*max (R-a) 0 * Real.sqrt ((d:ℝ)/((k:ℝ)+1))

theorem localRiskBudget_average {N d : ℕ} (hN : 0 < N) {a R C : ℝ} (hC : 0 ≤ C) :
    (∑ k ∈ Finset.range N,localRiskBudget a R C d k)/(N:ℝ) ≤
      a + 2*C*max (R-a) 0 * Real.sqrt ((d:ℝ)/(N:ℝ)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hm : 0 ≤ C*max (R-a) 0*Real.sqrt (d:ℝ) :=
    mul_nonneg (mul_nonneg hC (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hsum := mul_le_mul_of_nonneg_left (inverse_sqrt_prefix N) hm
  have hfun (k : ℕ) : localRiskBudget a R C d k =
      a + (C*max (R-a) 0*Real.sqrt (d:ℝ))*(1/Real.sqrt ((k:ℝ)+1)) := by
    rw [localRiskBudget,Real.sqrt_div (Nat.cast_nonneg d)]
    ring
  simp_rw [hfun]
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]
  apply (div_le_iff₀ hn).mpr
  refine (add_le_add_left hsum _).trans_eq ?_
  rw [Real.sqrt_div (Nat.cast_nonneg d)]
  have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hn
  have he : (N:ℝ) / Real.sqrt (N:ℝ) = Real.sqrt (N:ℝ) := by
    apply (div_eq_iff hs.ne').mpr
    nlinarith [Real.sq_sqrt hn.le]
  calc
    _ = a*N + 2*C*max (R-a) 0*Real.sqrt (d:ℝ)*((N:ℝ)/Real.sqrt (N:ℝ)) := by rw [he]; ring
    _ = _ := by ring

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.localRiskBudget_average
