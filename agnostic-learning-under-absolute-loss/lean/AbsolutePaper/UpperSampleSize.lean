import AbsolutePaper.RiskRates

namespace AbsolutePAC.Risk

theorem sample_size_absorbs_remainder {n d : ℕ} {R a C ε δ : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a) (hC : 0 ≤ C) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hn : max (8*C^2) 64 * (R^2/ε^2)*((d:ℝ)+Real.log (1/δ)) ≤ n) :
    2*C*max (R-a) 0*Real.sqrt ((d:ℝ)/(n+1)) +
      4*R*Real.sqrt (2*Real.log (1/δ)/(n+1)) ≤ ε := by
  let N : ℝ := (n:ℝ)+1
  let ℓ := Real.log (1/δ)
  let K := max (8*C^2) 64
  let S := 2*C*max (R-a) 0*Real.sqrt ((d:ℝ)/N)
  let T := 4*R*Real.sqrt (2*ℓ/N)
  have hN : 0 < N := by unfold N; positivity
  have hℓ : 0 ≤ ℓ := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ'))
  have hK : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 64).trans (le_max_right _ _)
  have hm : max (R-a) 0 ≤ R := max_le (by linarith) hR.le
  have hS₀ : 0 ≤ S := by unfold S; positivity
  have hT₀ : 0 ≤ T := by unfold T; positivity
  have hS : S^2 ≤ 4*C^2*R^2*((d:ℝ)/N) := by
    unfold S
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hN.le)]
    norm_num
    gcongr <;> positivity
  have hT : T^2 = 32*R^2*ℓ/N := by
    unfold T
    rw [mul_pow,mul_pow,Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hℓ) hN.le)]
    ring
  have hbound : (S+T)^2 ≤ K*R^2*((d:ℝ)+ℓ)/N := by
    have h1 : 8*C^2*R^2*(d:ℝ) ≤ K*R^2*(d:ℝ) := by
      gcongr
      exact le_max_left _ _
    have h2 : 64*R^2*ℓ ≤ K*R^2*ℓ := by
      gcongr
      exact le_max_right _ _
    have h3 := (div_le_div_of_nonneg_right (add_le_add h1 h2) hN.le)
    rw [add_div,add_div] at h3
    rw [mul_add,add_div]
    calc
      (S+T)^2 ≤ 2*S^2+2*T^2 := by nlinarith [sq_nonneg (S-T)]
      _ ≤ 8*C^2*R^2*(d:ℝ)/N+64*R^2*ℓ/N := by
        have he : 2*(4*C^2*R^2*((d:ℝ)/N)) = 8*C^2*R^2*(d:ℝ)/N := by ring
        have ht : 2*T^2 = 64*R^2*ℓ/N := by rw [hT]; ring
        rw [ht,← he]
        gcongr
      _ ≤ _ := h3
  have hchoose : K*R^2*((d:ℝ)+ℓ)/N ≤ ε^2 := by
    have hin : K*(R^2/ε^2)*((d:ℝ)+ℓ) ≤ N := hn.trans (by unfold N; linarith)
    have hmul := mul_le_mul_of_nonneg_right hin (sq_nonneg ε)
    apply (div_le_iff₀ hN).mpr
    have he : K*(R^2/ε^2)*((d:ℝ)+ℓ)*ε^2 = K*R^2*((d:ℝ)+ℓ) := by field_simp
    rw [he] at hmul
    simpa [mul_comm] using hmul
  change S+T ≤ ε
  nlinarith [hbound.trans hchoose]

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.sample_size_absorbs_remainder
