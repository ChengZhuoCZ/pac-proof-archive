import AbsolutePaper.ChainSigns
import AbsolutePaper.ChainCell
import AbsolutePaper.ChainEntropy

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sign_cell_information (A : Finset (I → Bool)) (hA : A.Nonempty) (z : I → ℝ) :
    ((∑ σ ∈ A, ∑ i, realSign (σ i) * z i) / A.card) ≤
      Real.sqrt (2 * Real.log ((Fintype.card (I→Bool) : ℝ)/A.card) * ∑ i, (z i)^2) := by
  classical
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hc' : (A.card : ℝ) ≤ Fintype.card (I→Bool) := by
    exact_mod_cast (Finset.card_le_univ A)
  have hlog : 0 ≤ Real.log ((Fintype.card (I→Bool) : ℝ)/A.card) :=
    Real.log_nonneg ((le_div_iff₀ hc).2 (by simpa using hc'))
  have hsq : 0 ≤ ∑ i, (z i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  apply optimized_entropy_cell hlog hsq
  intro lambda _
  let B : ℝ := lambda^2*(∑ i, (z i)^2)/2
  have hEq₁ (σ : I→Bool) :
      lambda * (∑ i, realSign (σ i)*z i) = ∑ i, realSign (σ i)*(lambda*z i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have heq₂ : (∑ i, (lambda*z i)^2)/2 = B := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    rfl
  have hmgf := sign_exp_average_le (fun i => lambda*z i)
  simp_rw [← hEq₁, heq₂] at hmgf
  have hcard : 0 < (Fintype.card (I→Bool) : ℝ) := lt_of_lt_of_le hc hc'
  have h := (div_le_iff₀ hcard).mp hmgf
  have h' := uniform_cell_log_mgf (fun σ => ∑ i, realSign (σ i)*z i) A hA lambda B
    (by simpa [mul_comm] using h)
  exact h'

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.sign_cell_information
