import AffineBound
import Mathlib.Data.Fintype.BigOperators

namespace CriticalEntropy
open scoped BigOperators

variable {R Y I : Type*} [Fintype R] [Nonempty R] [Fintype Y] [Fintype I]

theorem signWalk_sqDist_bound (P : FiniteLaw Y) (x : R → I → ℝ) (y : Y → I → ℝ)
    (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hx : ∀ r i, |x r i| ≤ A) (hy : ∀ z i, |y z i| ≤ A)
    (hI : 0 < Fintype.card I) (n : ℕ) :
    signWalk P (fun z r => L * (nL2 (fun i => x r i-y z i))^2) n (fun _ => 0)
      ≤ 3*L*A^2*Real.sqrt (n:ℝ) := by
  classical
  let m : ℝ := Fintype.card I
  have hm : 0 < m := Nat.cast_pos.mpr hI
  let q (r : R) : Option I → ℝ
    | none => L * ((∑ i, (x r i)^2) / m)
    | some i => -(2*L*x r i/m)
  let b (z : Y) : Option I → ℝ
    | none => 1
    | some i => y z i
  let C : Option I → ℝ
    | none => L*A^2
    | some _ => 2*L*A/m
  let B : Option I → ℝ
    | none => 1
    | some _ => A
  let c (z : Y) := L * ((∑ i, (y z i)^2) / m)
  have hC (i : Option I) : 0 ≤ C i := by cases i <;> dsimp [C] <;> positivity
  have hsquare {v : ℝ} (h : |v| ≤ A) : v^2 ≤ A^2 := by
    rw [← sq_abs v]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have hq (r : R) (i : Option I) : |q r i| ≤ C i := by
    cases i with
    | none =>
      dsimp [q,C]
      rw [abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ hL
      apply (div_le_iff₀ hm).mpr
      calc
        ∑ i, (x r i)^2 ≤ ∑ _ : I, A^2 := Finset.sum_le_sum fun i _ => hsquare (hx r i)
        _ = A^2*m := by simp [m,mul_comm]
    | some i =>
      dsimp [q,C]
      rw [abs_neg,abs_div,abs_mul,abs_of_nonneg (show 0 ≤ 2*L by positivity),abs_of_pos hm]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hx r i) (by positivity)) hm.le
  have hb (z : Y) (i : Option I) : (b z i)^2 ≤ (B i)^2 := by
    cases i with
    | none => exact le_rfl
    | some i => exact hsquare (hy z i)
  have hf : (fun z r => L * (nL2 (fun i => x r i-y z i))^2) =
      (fun z => affine q (b z) (c z)) := by
    funext z r
    rw [nL2_sq]
    unfold affine
    rw [Fintype.sum_option]
    simp only [q,b,c,mul_one]
    simp_rw [show ∀ i : I, -(2*L*x r i/m)*y z i = -(2*L/m)*(x r i*y z i) by intro; ring]
    rw [← Finset.mul_sum]
    have hexpand (i : I) : (x r i-y z i)^2 = (x r i)^2 - 2*(x r i*y z i)+(y z i)^2 := by ring
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [m]
    ring
  rw [hf, show (fun _ : R => (0:ℝ)) = affine q (fun _ => 0) 0 by ext; simp [affine]]
  refine (signWalk_affine_bound P q b C B c hC hq hb n (fun _ => 0) 0).trans_eq ?_
  rw [Fintype.sum_option]
  simp only [C, B, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, add_zero, one_pow, mul_one,
      Real.sqrt_mul (show (0:ℝ) ≤ n by positivity), Real.sqrt_sq hA,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [← show m = (Fintype.card I:ℝ) from rfl]
  field_simp [hm.ne']
  <;> ring

#print axioms signWalk_sqDist_bound
end CriticalEntropy
