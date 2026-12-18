import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Lower

open scoped BigOperators

variable {I : Type*} [Fintype I]

noncomputable def tv (p q : I → ℝ) : ℝ := (∑ i, |p i-q i|)/2

noncomputable def affinity (p q : I → ℝ) : ℝ := ∑ i, Real.sqrt (p i)*Real.sqrt (q i)

theorem tv_sq_le (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    tv p q ^ 2 ≤ 1 - affinity p q ^ 2 := by
  let a (i : I) := Real.sqrt (p i)
  let b (i : I) := Real.sqrt (q i)
  have ha (i : I) : 0 ≤ a i := Real.sqrt_nonneg _
  have hb (i : I) : 0 ≤ b i := Real.sqrt_nonneg _
  have ha2 (i : I) : a i ^ 2 = p i := Real.sq_sqrt (hp i)
  have hb2 (i : I) : b i ^ 2 = q i := Real.sq_sqrt (hq i)
  have hfact (i : I) : |p i-q i| = |a i - b i| * (a i + b i) := by
    rw [← abs_of_nonneg (add_nonneg (ha i) (hb i)), ← abs_mul]
    congr 1
    rw [← ha2 i, ← hb2 i]
    ring
  have hminus : (∑ i, |a i-b i|^2) = 2 - 2*affinity p q := by
    have h (i : I) : |a i-b i|^2 = p i+q i-2*(a i*b i) := by
      rw [sq_abs, ← ha2 i, ← hb2 i]
      ring
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp1,hq1]
    norm_num [affinity,a,b]
  have hplus : (∑ i, (a i+b i)^2) = 2 + 2*affinity p q := by
    have h (i : I) : (a i+b i)^2 = p i+q i+2*(a i*b i) := by
      rw [← ha2 i, ← hb2 i]
      ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, hp1,hq1]
    norm_num [affinity,a,b]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : I => |a i-b i|) (fun i : I => a i+b i)
  simp_rw [← hfact] at hcs
  rw [hminus,hplus] at hcs
  unfold tv
  nlinarith only [hcs]

theorem tv_le_sqrt (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    tv p q ≤ Real.sqrt (1-affinity p q ^ 2) := by
  have h := tv_sq_le p q hp hq hp1 hq1
  exact Real.le_sqrt_of_sq_le h

theorem affinity_prod {J : Type*} [Fintype J]
    (p q : I → ℝ) (r s : J → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    affinity (fun x : I × J => p x.1 * r x.2) (fun x => q x.1 * s x.2) =
      affinity p q * affinity r s := by
  unfold affinity
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.sqrt_mul (hp i),Real.sqrt_mul (hq i)]
  ring

end AbsolutePAC.Lower

#print axioms AbsolutePAC.Lower.tv_le_sqrt
#print axioms AbsolutePAC.Lower.affinity_prod

namespace AbsolutePAC.Lower

open scoped BigOperators

variable {I : Type*} [Fintype I]

theorem test_gap_le_tv (p q g : I → ℝ) (hg : ∀ i, |g i| ≤ 1) :
    ((∑ i, p i * g i) - (∑ i, q i * g i))/2 ≤ tv p q := by
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul]
  calc
    _ ≤ |(p i-q i)*g i| := le_abs_self _
    _ = |p i-q i| * |g i| := abs_mul ..
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (hg i)

theorem one_sub_pow_le (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (k : ℕ) :
    1-(1-x)^k ≤ x*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have hl : x * (1-x)^k ≤ x := by
      have hh : (1-x)^k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact mul_le_of_le_one_right hx hh
    nlinarith only [ih,hl]

theorem testing_power_le (β : ℝ) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (k : ℕ) :
    Real.sqrt (1-(1-β^2)^k) ≤ β*Real.sqrt k := by
  have hsq : 0 ≤ β^2 := sq_nonneg _
  have hsq' : β^2 ≤ 1 := by nlinarith
  refine (Real.sqrt_le_sqrt (one_sub_pow_le (β^2) hsq hsq' k)).trans_eq ?_
  rw [Real.sqrt_mul hsq,Real.sqrt_sq hβ]

end AbsolutePAC.Lower

#print axioms AbsolutePAC.Lower.test_gap_le_tv
#print axioms AbsolutePAC.Lower.testing_power_le
