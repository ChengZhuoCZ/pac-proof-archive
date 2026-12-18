import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CriticalEntropy

theorem interleaved_radius_slack {γ ε s : ℝ}
    (hγ : 0 < γ) (hγ2 : γ ≤ 2) (hε : 0 < ε) (hε1 : ε < 1)
    (hs : γ ≤ s) (hs' : s < γ+ε/8) :
    ε/8 + s*(Real.sqrt (1/4+2*(ε^2/4096)) + Real.sqrt (ε^2/4096)) <
      γ/2+ε := by
  have he : 0 ≤ ε/64 := by positivity
  have heq : Real.sqrt (ε^2/4096) = ε/64 := by
    rw [show ε^2/4096 = (ε/64)^2 by ring, Real.sqrt_sq he]
  have heq' : Real.sqrt (1/4+2*(ε^2/4096)) ≤ 1/2+ε/32 := by
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 1/4+2*(ε^2/4096) by positivity)
    have hnn := Real.sqrt_nonneg (1/4+2*(ε^2/4096))
    by_contra! hh
    have hmul := mul_pos (sub_pos.mpr hh)
      (show 0 < Real.sqrt (1/4+2*(ε^2/4096))+(1/2+ε/32) by positivity)
    nlinarith
  have hs0 : 0 < s := lt_of_lt_of_le hγ hs
  have hs3 : s < 3 := by linarith
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_right heq' (ε/64)) hs0.le
  have hmul' := mul_pos (sub_pos.mpr hs3) (show 0 < ε/32+ε/64 by positivity)
  rw [heq]
  linarith
#print axioms interleaved_radius_slack

open scoped BigOperators in
theorem hermite_nat (w q : ℕ) (hq : 0 < q) :
    (∑ j ∈ Finset.range q, (w+j)/q) = w := by
  let a := w/q
  let v := w%q
  have hv : v < q := Nat.mod_lt w hq
  have hw : q*a+v = w := Nat.div_add_mod w q
  have pointwise (j : ℕ) (hj : j ∈ Finset.range q) :
      (w+j)/q = a + (if q-v ≤ j then 1 else 0) := by
    have hj' := Finset.mem_range.mp hj
    rw [show w+j = q*a+(v+j) by omega, Nat.mul_add_div hq]
    congr 1
    split
    · exact Nat.div_eq_of_lt_le (by simp; omega) (by simp [Nat.two_mul]; omega)
    · exact Nat.div_eq_of_lt (by omega)
  rw [Finset.sum_congr rfl pointwise, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hf : (Finset.range q).filter (fun j => q-v ≤ j) = Finset.Ico (q-v) q := by
    ext j
    simp [and_comm]
  rw [hf]
  simp [Nat.sub_sub_self hv.le, hw]

#print axioms hermite_nat

noncomputable def interleave (β v : ℝ) (q j : ℕ) : ℕ := (⌊(v+1)/β⌋₊+j)/q

noncomputable def interleaveThreshold (β : ℝ) (q j t : ℕ) : ℝ :=
  -1 + (((t:ℝ)+1/2)*q-j)*β

theorem interleave_plus {β v γ : ℝ} {q j t : ℕ}
    (hβ : 0 < β) (hv : -1 ≤ v) (hq : 0 < q) (hγ : γ ≤ (q:ℝ)*β)
    (ht : t < interleave β v q j) :
    γ/2 ≤ v - interleaveThreshold β q j t := by
  let w := ⌊(v+1)/β⌋₊
  have hnat : (t+1)*q ≤ w+j := (Nat.le_div_iff_mul_le hq).mp ht
  have hc : ((t:ℝ)+1)*(q:ℝ) ≤ (w:ℝ)+(j:ℝ) := by exact_mod_cast hnat
  have hw := Nat.floor_le (show 0 ≤ (v+1)/β from div_nonneg (by linarith) hβ.le)
  have hf : (w:ℝ)*β ≤ v+1 := (le_div_iff₀ hβ).mp hw
  have hh := mul_le_mul_of_nonneg_right hc hβ.le
  unfold interleaveThreshold
  linarith

theorem interleave_minus {β v γ : ℝ} {q j t : ℕ}
    (hβ : 0 < β) (hq : 0 < q) (hγ : γ ≤ (q:ℝ)*β)
    (ht : interleave β v q j < t) :
    γ/2 ≤ interleaveThreshold β q j t - v := by
  let w := ⌊(v+1)/β⌋₊
  have hnat' : w+j < t*q := (Nat.div_lt_iff_lt_mul hq).mp ht
  have hnat : w+1+j ≤ t*q := by omega
  have hc : (w:ℝ)+1+(j:ℝ) ≤ (t:ℝ)*(q:ℝ) := by exact_mod_cast hnat
  have hw := Nat.lt_floor_add_one ((v+1)/β)
  have hf : v+1 < ((w:ℝ)+1)*β := (div_lt_iff₀ hβ).mp hw
  have hh := mul_le_mul_of_nonneg_right hc hβ.le
  unfold interleaveThreshold
  linarith

#print axioms interleave_plus
#print axioms interleave_minus
end CriticalEntropy
