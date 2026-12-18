import FiniteLaw
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq κ]

noncomputable def pi (Q : κ → FiniteLaw α) : FiniteLaw (κ → α) where
  w := fun x => ∏ i, (Q i).w (x i)
  w_nonneg := fun _ => Finset.prod_nonneg (fun i _ => (Q i).w_nonneg _)
  w_sum := by
    rw [← Fintype.prod_sum]
    simp_rw [fun i => (Q i).w_sum]
    simp

theorem pi_E_prod (Q : κ → FiniteLaw α) (f : κ → α → ℝ) :
    (pi Q).E (fun x => ∏ i, f i (x i)) = ∏ i, (Q i).E (f i) := by
  unfold E pi
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (Q i).w a*f i a)).symm

theorem pi_E_iid_product (P : FiniteLaw α) (f : α → ℝ) :
    (pi (κ := κ) (fun _ => P)).E (fun x => ∏ i, f (x i)) = (P.E f)^Fintype.card κ := by
  rw [pi_E_prod]
  simp

def marginal (P : FiniteLaw ι) (K : ι → FiniteLaw α) (a : α) : ℝ :=
  P.E (fun x => (K x).w a)

theorem marginal_nonneg (P : FiniteLaw ι) (K : ι → FiniteLaw α) (a : α) :
    0 ≤ marginal P K a := P.E_nonneg (fun x => (K x).w_nonneg a)

theorem marginal_zero_weight (P : FiniteLaw ι) (K : ι → FiniteLaw α) (a : α)
    (h : marginal P K a = 0) (x : ι) :
    P.w x * (K x).w a = 0 := by
  have hx : P.w x * (K x).w a ≤ marginal P K a :=
    Finset.single_le_sum (fun i _ => mul_nonneg (P.w_nonneg i) ((K i).w_nonneg a)) (Finset.mem_univ x)
  rw [h] at hx
  exact le_antisymm hx (mul_nonneg (P.w_nonneg x) ((K x).w_nonneg a))

noncomputable def posterior (P : FiniteLaw ι) (K : ι → FiniteLaw α)
    (a : α) : FiniteLaw ι :=
  if h : 0 < marginal P K a then
    ⟨fun x => P.w x*(K x).w a/marginal P K a,
      fun x => div_nonneg (mul_nonneg (P.w_nonneg x) ((K x).w_nonneg a)) h.le,
      by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        change marginal P K a * (marginal P K a)⁻¹ = 1
        exact mul_inv_cancel₀ h.ne'⟩
  else P

theorem posterior_weight_bayes (P : FiniteLaw ι) (K : ι → FiniteLaw α)
    (a : α) (x : ι) : marginal P K a*(posterior P K a).w x = P.w x*(K x).w a := by
  unfold posterior
  split
  · rename_i h
    field_simp
  · rename_i h
    have hz : marginal P K a = 0 := le_antisymm (le_of_not_gt h) (marginal_nonneg _ _ _)
    rw [hz,zero_mul,marginal_zero_weight P K a hz x]

theorem posterior_support (P : FiniteLaw ι) (K : ι → FiniteLaw α)
    (a : α) (x : ι) (ha : 0 < marginal P K a)
    (hx : 0 < (posterior P K a).w x) : 0 < (K x).w a := by
  have hprod := mul_pos ha hx
  rw [posterior_weight_bayes] at hprod
  by_contra! h
  exact (not_le_of_gt hprod) (mul_nonpos_of_nonneg_of_nonpos (P.w_nonneg x) h)

#print axioms pi_E_prod
#print axioms posterior_weight_bayes
#print axioms posterior_support
end CriticalEntropy.FiniteLaw
