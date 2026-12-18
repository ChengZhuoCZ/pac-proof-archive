import AbsolutePaper.HardFamily
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace AbsolutePAC.Lower

noncomputable def uniformAbsRisk {I : Type*} [Fintype I] (R : ℝ) (s : I → Bool) (h : I → ℝ) : ℝ :=
  (∑ i, |h i-R*sign (s i)|)/(Fintype.card I : ℝ)

noncomputable def signedAverage {J K : Type*} [Fintype J] [Fintype K] (R : ℝ)
    (θ : J → Bool) (h : J × K → ℝ) :=
  (∑ x : J × K, sign (θ x.1)*h x)/((Fintype.card (J × K):ℝ)*R)

theorem sign_sq (s : Bool) : sign s ^ 2 = 1 := by cases s <;> norm_num [sign]

theorem abs_sign (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]

theorem uniformAbsRisk_comparator {J K : Type*} [Fintype J] [Fintype K] [Nonempty J] [Nonempty K]
    {R b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (hR : b+w=R)
    (θ : J → Bool) (s : J × K → Bool) (h : J × K → ℝ)
    (hh : ∀ i, h i ∈ Set.Icc (-R) R) :
    uniformAbsRisk R s h - uniformAbsRisk R s (hardValue b w θ s) =
      w + (∑ i : J × K, (b*sign (θ i.1)-h i)*sign (s i))/(Fintype.card (J × K):ℝ) := by
  unfold uniformAbsRisk
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [fun i => hardRisk_pointwise hb hw hR (hh i) θ s i, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : (Fintype.card (J × K) : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card (J × K) ≠ 0)
  field_simp
  ring

theorem mean_replacement {J K : Type*} [Fintype J] [Fintype K] [Nonempty J] [Nonempty K]
    {R b β : ℝ} (hR : 0 < R) (θ : J → Bool) (h : J × K → ℝ) :
    (∑ i : J × K, (b*sign (θ i.1)-h i)*(β*sign (θ i.1)))/(Fintype.card (J × K):ℝ) =
      β*(b-R*signedAverage R θ h) := by
  unfold signedAverage
  have hi (i : J × K) : (b*sign (θ i.1)-h i)*(β*sign (θ i.1)) =
      b*β - β*(sign (θ i.1)*h i) := by nlinarith [congrArg (fun z : ℝ => b*β*z) (sign_sq (θ i.1))]
  simp_rw [hi, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : (Fintype.card (J × K) : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card (J × K) ≠ 0)
  field_simp
  ring

theorem correlation_forced {R b w β a ε t : ℝ} (hR : 0 < R) (he : 0 < ε)
    (hb : R/2 ≤ b) (hw : a-w ≤ ε) (hβ : β = 12*ε/R)
    (h : w + β*(b-R*t)-ε ≤ a+ε) : 1/4 ≤ t := by
  rw [hβ] at h
  have H : (12*ε/R)*(b-R*t) ≤ 3*ε := by linarith
  have HH := (div_le_iff₀ hR).mp (show 12*ε*(b-R*t)/R ≤ 3*ε by
    convert H using 1 <;> ring)
  have H' : 12*(b-R*t) ≤ 3*R := le_of_mul_le_mul_left (show ε*(12*(b-R*t)) ≤ ε*(3*R) by nlinarith only [HH]) he
  apply le_of_mul_le_mul_left (a := R) _ hR
  nlinarith only [H',hb]

#print axioms uniformAbsRisk_comparator
#print axioms mean_replacement
#print axioms correlation_forced
end AbsolutePAC.Lower
