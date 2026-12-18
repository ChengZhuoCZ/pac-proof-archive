import BlockKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace CriticalEntropy

private theorem two_signs (u a L : ℝ) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    (∑ b : Bool, Real.exp (-L * ((u + (if b then a else -a))^2))) ≤
    2 * Real.exp (-L * a^2 - L/2*u^2) := by
  rw [Fintype.univ_bool, Finset.sum_insert (by simp), Finset.sum_singleton, add_comm]
  simp only [Bool.false_eq_true, if_false, if_true]
  have H : Real.exp (-L * (u + -a)^2) + Real.exp (-L * (u+a)^2) =
      2 * Real.exp (-L*(u^2+a^2)) * Real.cosh (2*L*a*u) := by
    rw [Real.cosh_eq]
    calc
      _ = Real.exp (-L*(u^2+a^2)+(2*L*a*u)) +
          Real.exp (-L*(u^2+a^2)+ -(2*L*a*u)) := by congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  rw [H]
  calc
    _ ≤ 2 * Real.exp (-L*(u^2+a^2)) * Real.exp ((2*L*a*u)^2/2) := by
      exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by positivity)
    _ = 2 * Real.exp (-L*(u^2+a^2) + (2*L*a*u)^2/2) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      have ha2 : a^2 ≤ 1/4 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
      have hLa : L*a^2 ≤ 1/4 := calc
        _ ≤ 1*a^2 := mul_le_mul_of_nonneg_right hL1 (sq_nonneg _)
        _ ≤ _ := by simpa using ha2
      have h := mul_nonneg (mul_nonneg hL (sq_nonneg u)) (sub_nonneg.mpr hLa)
      nlinarith only [h]

theorem blockSwitch_mgf {d m : ℕ} (t : Fin d → Fin (m+1)) (y : Fin (d*m) → ℝ)
    {a L : ℝ} (hL : 0 ≤ L) (hL1 : L ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    (∑ b : Fin (d*m) → Bool, Real.exp (-L * sqEuclidean (blockRow a t b) y)) ≤
      2^(d*m) * Real.exp (-L*(d*m : ℕ)*a^2 - L/2 * sqEuclidean (blockBase t) y) := by
  classical
  let u (j : Fin (d*m)) := blockBase t j-y j
  let f (j : Fin (d*m)) (b : Bool) := Real.exp (-L*(u j+(if b then a else -a))^2)
  have hk (b : Fin (d*m) → Bool) :
      Real.exp (-L * sqEuclidean (blockRow a t b) y) = ∏ j, f j (b j) := by
    simp only [f, ← Real.exp_sum, sqEuclidean, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold blockRow u blockBase
    ring
  simp_rw [hk, ← Fintype.prod_sum]
  calc
    _ ≤ ∏ j : Fin (d*m), (2 * Real.exp (-L*a^2 - L/2*(u j)^2)) :=
      Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
        (fun j _ => two_signs (u j) a L hL hL1 ha ha')
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 2
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum Finset.univ (fun j => (u j)^2) (L/2)]
      simp only [sqEuclidean, u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      ring

#print axioms blockSwitch_mgf
end CriticalEntropy
