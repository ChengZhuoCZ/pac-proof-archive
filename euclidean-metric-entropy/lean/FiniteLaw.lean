import IntegerGap

open scoped BigOperators
namespace CriticalEntropy

structure FiniteLaw (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1

namespace FiniteLaw
variable {ι : Type*} [Fintype ι] (P : FiniteLaw ι)

def E (a : ι → ℝ) : ℝ := ∑ i, P.w i*a i

def E₂ (a : ι → ι → ℝ) : ℝ := P.E (fun i => P.E (a i))

theorem E_const (r : ℝ) : P.E (fun _ => r) = r := by
  simp [E,← Finset.sum_mul,P.w_sum]

theorem E_add (a b : ι → ℝ) : P.E (fun i => a i+b i) = P.E a+P.E b := by
  simp only [E,mul_add,Finset.sum_add_distrib]

theorem E_sub (a b : ι → ℝ) : P.E (fun i => a i-b i) = P.E a-P.E b := by
  simp only [E,mul_sub,Finset.sum_sub_distrib]

theorem E_smul (r : ℝ) (a : ι → ℝ) : P.E (fun i => r*a i) = r*P.E a := by
  simp only [E, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem E_mono {a b : ι → ℝ} (h : ∀ i, a i ≤ b i) : P.E a ≤ P.E b :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (P.w_nonneg i))

theorem E_nonneg {a : ι → ℝ} (h : ∀ i, 0 ≤ a i) : 0 ≤ P.E a := by
  simpa only [P.E_const] using P.E_mono h

theorem E₂_nonneg {a : ι → ι → ℝ} (h : ∀ i j, 0 ≤ a i j) : 0 ≤ P.E₂ a :=
  P.E_nonneg (fun i => P.E_nonneg (h i))

theorem E₂_mono {a b : ι → ι → ℝ} (h : ∀ i j, a i j ≤ b i j) : P.E₂ a ≤ P.E₂ b :=
  P.E_mono (fun i => P.E_mono (h i))

theorem E₂_mul (a b : ι → ℝ) : P.E₂ (fun i j => a i*b j) = P.E a*P.E b := by
  unfold E₂
  have h : (fun i => P.E (fun j => a i*b j)) = (fun i => P.E b * a i) := by
    funext i
    rw [P.E_smul, mul_comm]
  rw [h, P.E_smul, mul_comm]

theorem E_sq_center (x : ι → ℝ) (a : ℝ) :
    P.E (fun i => (a-x i)^2) =
      P.E (fun i => (x i-P.E x)^2)+(a-P.E x)^2 := by
  let z := P.E x
  have h₀ : P.E (fun i => x i-z) = 0 := by simp [E_sub, E_const, z]
  have hEq : (fun i => (a-x i)^2) =
      (fun i => (x i-z)^2 + ((a-z)^2 - 2*(a-z)*(x i-z))) := by
    funext i
    ring
  rw [hEq,E_add,E_sub,E_const,E_smul,h₀,mul_zero,sub_zero]

theorem E₂_pair_sq (x : ι → ℝ) :
    P.E₂ (fun i j => (x i-x j)^2) = 2*P.E (fun i => (x i-P.E x)^2) := by
  unfold E₂
  simp_rw [E_sq_center]
  rw [E_add,E_const]
  ring

end FiniteLaw
#print axioms FiniteLaw.E₂_mul
#print axioms FiniteLaw.E₂_pair_sq
end CriticalEntropy
