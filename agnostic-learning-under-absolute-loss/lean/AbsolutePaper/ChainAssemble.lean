import AbsolutePaper.ChainLimit

namespace AbsolutePAC.Partial
open scoped BigOperators

theorem chained_rademacher_of_certificates
    (T m v K : ℝ) (hm : 0 ≤ m) (hv : 0 ≤ v) (hK : 0 ≤ K)
    (corr energy entropy : ℕ → ℝ) (hc0 : corr 0 = 0)
    (he : ∀ j, 0 ≤ energy j ∧ energy j ≤ 32*m*(1/2:ℝ)^j)
    (hh : ∀ j, 0 ≤ entropy j ∧ entropy j ≤ K*v*((j:ℝ)+3)^3)
    (hinc : ∀ j, corr (j+1)-corr j ≤ Real.sqrt (2*entropy j*energy j))
    (hterm : ∀ j, T ≤ corr j + 2*m*(1/2:ℝ)^j) :
    T ≤ 8 * Real.sqrt (K*m*v) *
      ∑' j : ℕ, ((j:ℝ)+3)^2 * (Real.sqrt (1/2))^j := by
  let q := Real.sqrt (1/2)
  let D := 8 * Real.sqrt (K*m*v)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hql : q < 1 := by
    dsimp [q]
    simpa using (Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1))
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hstep (j : ℕ) :
      corr (j+1)-corr j ≤ D * (((j:ℝ)+3)^2*q^j) := by
    apply (hinc j).trans
    have hp : 1 ≤ ((j:ℝ)+3) := by linarith [(Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
    have hmono : 2*entropy j*energy j ≤
        64*(K*m*v)*(((j:ℝ)+3)^2)^2*((1/2:ℝ)^j) := by
      have he' := (he j).2
      have hh' := (hh j).2
      have hmult := mul_le_mul hh' he' (he j).1
        (mul_nonneg (mul_nonneg hK hv) (pow_nonneg (by linarith) _))
      have hp4 : ((j:ℝ)+3)^3 ≤ (((j:ℝ)+3)^2)^2 := by
        have hm := mul_le_mul_of_nonneg_left hp (pow_nonneg (show 0 ≤ (j:ℝ)+3 by linarith) 3)
        nlinarith only [hm]
      have hp4' := mul_le_mul_of_nonneg_left hp4
        (show 0 ≤ 32*(K*m*v)*(1/2:ℝ)^j from
          mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hK hm) hv))
            (pow_nonneg (by norm_num) _))
      nlinarith only [hmult,hp4']
    apply (Real.sqrt_le_sqrt hmono).trans_eq
    have hn : 0 ≤ K*m*v := mul_nonneg (mul_nonneg hK hm) hv
    have hpq (k : ℕ) : Real.sqrt ((1/2:ℝ)^k) = q^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg (by norm_num) _), ih, pow_succ]
    rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) hn) (sq_nonneg _)),
      Real.sqrt_mul (mul_nonneg (by norm_num) hn),
      Real.sqrt_mul (by norm_num : 0 ≤ (64:ℝ)),
      Real.sqrt_sq (sq_nonneg _), hpq j]
    rw [show Real.sqrt (64:ℝ) = 8 by
      rw [show (64:ℝ) = 8^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    unfold D
    ring
  have hc (J : ℕ) : corr J ≤ D * ∑ j ∈ Finset.range J, ((j:ℝ)+3)^2*q^j := by
    induction J with
    | zero => simp [hc0]
    | succ J ih => rw [Finset.sum_range_succ]; linarith [hstep J]
  change T ≤ D * ∑' j : ℕ, ((j:ℝ)+3)^2 * q^j
  apply finite_chain_limit (B := 2*m) (mul_nonneg (by norm_num) hm) hD hq hql
  intro J
  linarith [hterm J,hc J]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.chained_rademacher_of_certificates
