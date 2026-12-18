import Kernel

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw
variable {R T : Type*} [Fintype R] [Fintype T]

noncomputable def observe (P : FiniteLaw R) (K : R → FiniteLaw T) : FiniteLaw T where
  w := P.marginal K
  w_nonneg := P.marginal_nonneg K
  w_sum := by
    unfold marginal E
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun r => (K r).w_sum, mul_one]
    exact P.w_sum

theorem posterior_expectation_joint (P : FiniteLaw R) (K : R → FiniteLaw T) (f : R → T → ℝ) :
    (P.observe K).E (fun t => (P.posterior K t).E (fun r => f r t)) =
      P.E (fun r => (K r).E (f r)) := by
  unfold E
  simp_rw [Finset.mul_sum]
  simp only [observe, ← mul_assoc, posterior_weight_bayes]
  exact Finset.sum_comm

theorem posterior_expectation_marginal (P : FiniteLaw R) (K : R → FiniteLaw T) (f : R → ℝ) :
    (P.observe K).E (fun t => (P.posterior K t).E f) = P.E f := by
  rw [P.posterior_expectation_joint K (fun r _ => f r)]
  simp_rw [E_const]

#print axioms posterior_expectation_joint
end CriticalEntropy.FiniteLaw
