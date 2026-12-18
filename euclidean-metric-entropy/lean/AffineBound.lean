import Symmetrize
import Mathlib.Data.Real.Sqrt

namespace CriticalEntropy

open scoped BigOperators

private theorem sqAbsAdd (a b B : ℝ) (n : ℕ) (h : b^2 ≤ B^2) :
    (Real.sqrt ((a+b)^2+(n:ℝ)*B^2)+Real.sqrt ((a-b)^2+(n:ℝ)*B^2))/2 ≤
       Real.sqrt (a^2+((n:ℝ)+1)*B^2) := by
  let u := Real.sqrt ((a+b)^2+(n:ℝ)*B^2)
  let v := Real.sqrt ((a-b)^2+(n:ℝ)*B^2)
  let w := Real.sqrt (a^2+((n:ℝ)+1)*B^2)
  have hu : u^2=(a+b)^2+(n:ℝ)*B^2 := Real.sq_sqrt (by positivity)
  have hv : v^2=(a-b)^2+(n:ℝ)*B^2 := Real.sq_sqrt (by positivity)
  have hw : w^2=a^2+((n:ℝ)+1)*B^2 := Real.sq_sqrt (by positivity)
  change (u+v)/2 ≤ w
  have hs : ((u+v)/2)^2 ≤ w^2 := by nlinarith [sq_nonneg (u-v)]
  exact le_of_sq_le_sq hs (Real.sqrt_nonneg _)

variable {I R Y : Type*} [Fintype I] [Fintype R] [Fintype Y] [Nonempty R]

noncomputable def affine (q : R → I → ℝ) (z : I → ℝ) (c : ℝ) (r : R) : ℝ :=
  ∑ i, q r i * z i + c

theorem signWalk_affine_bound (P : FiniteLaw Y) (q : R → I → ℝ) (b : Y → I → ℝ)
    (C B : I → ℝ) (c : Y → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hq : ∀ r i, |q r i| ≤ C i) (hb : ∀ y i, (b y i)^2 ≤ (B i)^2)
    (n : ℕ) (z : I → ℝ) (t : ℝ) :
    signWalk P (fun y => affine q (b y) (c y)) n (affine q z t) ≤
      ∑ i, C i * Real.sqrt ((z i)^2+(n:ℝ)*(B i)^2) + t := by
  induction n generalizing z t with
  | zero =>
    simp only [signWalk, Nat.cast_zero, zero_mul, add_zero, Real.sqrt_sq_eq_abs]
    apply ciSup_le
    intro r
    unfold affine
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i _
    calc
      q r i*z i ≤ |q r i*z i| := le_abs_self _
      _ = |q r i| * |z i| := abs_mul _ _
      _ ≤ C i * |z i| := mul_le_mul_of_nonneg_right (hq r i) (abs_nonneg _)
  | succ n ih =>
    simp only [signWalk]
    let K : ℝ := ∑ i, C i * Real.sqrt ((z i)^2+((n+1:ℕ):ℝ)*(B i)^2) + t
    change _ ≤ K
    rw [← P.E_const K]
    apply P.E_mono
    intro y
    have hplus : (fun r => affine q z t r+affine q (b y) (c y) r) =
        affine q (fun i => z i + b y i) (t+c y) := by
      funext r
      simp only [affine,mul_add,Finset.sum_add_distrib]
      ring
    have hminus : (fun r => affine q z t r-affine q (b y) (c y) r) =
        affine q (fun i => z i - b y i) (t-c y) := by
      funext r
      simp only [affine,mul_sub,Finset.sum_sub_distrib]
      ring
    rw [hplus,hminus]
    have hp := ih (fun i => z i + b y i) (t+c y)
    have hm := ih (fun i => z i - b y i) (t-c y)
    refine (div_le_div_of_nonneg_right (add_le_add hp hm) (by norm_num)).trans ?_
    change _ ≤ K
    dsimp only [K]
    simp only [Nat.cast_add, Nat.cast_one]
    have hE :
      ((∑ i, C i * Real.sqrt ((z i+b y i)^2+(n:ℝ)*(B i)^2))+(t+c y)+
        ((∑ i, C i * Real.sqrt ((z i-b y i)^2+(n:ℝ)*(B i)^2))+(t-c y)))/2 =
      (∑ i, C i * ((Real.sqrt ((z i+b y i)^2+(n:ℝ)*(B i)^2)+
        Real.sqrt ((z i-b y i)^2+(n:ℝ)*(B i)^2))/2)) + t := by
      simp only [div_eq_mul_inv, ← mul_assoc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    rw [hE]
    exact add_le_add_right (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (sqAbsAdd (z i) (b y i) (B i) n (hb y i)) (hC i)) t

#print axioms signWalk_affine_bound
end CriticalEntropy
