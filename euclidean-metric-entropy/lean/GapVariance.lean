import GapPair

open scoped BigOperators
namespace CriticalEntropy

def oddWeight (y : ℤ) : ℝ := if y%2=0 then 0 else 1

theorem pair_sq_le_parity (x y : ℤ) :
    ((x:ℝ)-y)^2 ≤ farPair x y +
      oddWeight x*(1-oddWeight y)+(1-oddWeight x)*oddWeight y := by
  by_cases h : 2 ≤ |x-y|
  · rw [farPair,if_pos h]
    unfold oddWeight
    split <;> split <;> linarith
  · have h₁ : |x-y| ≤ 1 := by omega
    have h₂ := abs_le.mp h₁
    by_cases hxy : x=y
    · subst y
      simp [farPair]
      unfold oddWeight
      split <;> norm_num
    · have he : x=y+1 ∨ y=x+1 := by omega
      have hx : (x:ℝ)-y=1 ∨ (x:ℝ)-y= -1 := by
        obtain hh | hh := he
        · left; have hh' : (x:ℝ)=(y:ℝ)+1 := by exact_mod_cast hh
          linarith
        · right; have hh' : (y:ℝ)=(x:ℝ)+1 := by exact_mod_cast hh
          linarith
      rw [farPair,if_neg h]
      unfold oddWeight
      split <;> split <;> rcases hx with hx|hx <;> rw [hx] <;> norm_num <;> omega

theorem finite_variance_gap {ι : Type*} [Fintype ι] (P : FiniteLaw ι) (x : ι → ℤ) (k : ℤ) :
    P.E (fun i => gap k (x i)) ≤
      P.E₂ (fun i j => farPair (x i) (x j))/2+
      (P.E (fun i => (x i:ℝ))-(k+1/2:ℝ))^2 := by
  let p := P.E (fun i => oddWeight (x i))
  let J := P.E₂ (fun i j => farPair (x i) (x j))
  have hP : P.E (fun i => 1-oddWeight (x i)) = 1-p := by rw [P.E_sub,P.E_const]
  have hp := P.E₂_mono (fun i j => pair_sq_le_parity (x i) (x j))
  have hAdd (a b : ι → ι → ℝ) :
      P.E₂ (fun i j => a i j+b i j) = P.E₂ a+P.E₂ b := by
    unfold FiniteLaw.E₂
    simp_rw [P.E_add]
  simp only [P.E₂_pair_sq,hAdd,P.E₂_mul,hP] at hp
  change 2*P.E (fun i => ((x i:ℝ)-P.E (fun i => (x i:ℝ)))^2) ≤
    J+p*(1-p)+(1-p)*p at hp
  have hv : P.E (fun i => ((x i:ℝ)-P.E (fun i => (x i:ℝ)))^2) ≤ J/2+1/4 := by
    nlinarith only [hp,sq_nonneg (p-1/2)]
  have hg := finite_mean_gap_identity P.w x k P.w_sum
  change P.E (fun i => gap k (x i)) =
      P.E (fun i => ((x i:ℝ)-P.E (fun j => (x j:ℝ)))^2) - 1/4 +
        (P.E (fun j => (x j:ℝ))-(k+1/2:ℝ))^2 at hg
  rw [hg]
  linarith

#print axioms finite_variance_gap
end CriticalEntropy
