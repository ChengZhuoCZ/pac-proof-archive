import FiniteMatching
import CoverNumberUpper

namespace CriticalEntropy

/-- Explicit version of the (O(d)) remainder in the finite matching theorem. -/
theorem fixed_scale_entropy_remainder :
    ∃ K : ℝ, 0 < K ∧ ∀ d m : ℕ, 0 < d → 2 ≤ m →
    ∃ V : Set (Fin (d*m) → ℝ), V.Finite ∧ V ⊆ Cube (d*m) ∧ fatDim V 1 = d ∧
      ∀ ε : ℝ, 1/(m:ℝ) ≤ ε → ε < 1 →
        |Real.log (finiteCoverNumber V (1/2+ε) false:ℝ) -
          (d:ℝ)*Real.log (1/ε)| ≤ K*(d:ℝ) := by
  obtain ⟨c,hc,hmatch⟩ := fixed_scale_finite_matching
  let K := |Real.log c| + Real.log 2
  refine ⟨K,by dsimp [K]; exact add_pos_of_nonneg_of_pos (abs_nonneg _) (Real.log_pos (by norm_num)),?_⟩
  intro d m hd hm
  obtain ⟨V,hf,hcube,hfat,hmatches⟩ := hmatch d m hd hm
  refine ⟨V,hf,hcube,hfat,?_⟩
  intro ε hε hε'
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hε0 : 0 < ε := (by positivity : 0 < 1/(m:ℝ)).trans_le hε
  have he : ε⁻¹ ≤ (m:ℝ) := by
    have hh := (inv_le_inv₀ hε0 (by positivity : 0 < 1/(m:ℝ))).mpr hε
    simpa only [one_div,inv_inv] using hh
  obtain ⟨hl,ku,hku,hlim⟩ := hmatches ε hε0 hε'
  rw [min_eq_right he] at hl hlim
  have hV : V.Nonempty := by
    by_contra hn
    have hc0 : Covers V (1/2+ε) 0 false := by
      refine ⟨fun z => Fin.elim0 z,?_⟩
      intro x hx
      exact (hn ⟨x,hx⟩).elim
    have hz := hl 0 hc0
    norm_num at hz
    exact (not_le_of_gt (by positivity : 0 < (c*ε⁻¹)^d)) hz
  let N := finiteCoverNumber V (1/2+ε) false
  obtain ⟨hN,hNp,hNku⟩ := coverNumber_pos_le hV (closed_of_open_cover hku)
  have hNp' : 0 < (N:ℝ) := by exact_mod_cast hNp
  have hlo := Real.log_le_log (by positivity : 0 < (c*ε⁻¹)^d) (hl N hN)
  have hhi := Real.log_le_log hNp' ((by exact_mod_cast hNku : (N:ℝ) ≤ (ku:ℝ)).trans hlim)
  have hinv : 1 ≤ ε⁻¹ := by
    simpa only [one_div] using (le_div_iff₀ hε0).mpr (by linarith : 1*ε ≤ 1)
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε0
  have hhi' := hhi.trans (Real.log_le_log (by positivity)
    (pow_le_pow_left₀ (by positivity) (show 1+ε⁻¹ ≤ 2*ε⁻¹ by linarith) d))
  rw [Real.log_pow,Real.log_mul hc.ne' hεinv.ne'] at hlo
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hεinv.ne'] at hhi'
  simp only [one_div,abs_le]
  have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log c))
    (show 0 ≤ (d:ℝ) by positivity)
  have h2 := mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    (show 0 ≤ (d:ℝ) by positivity)
  have h3 := mul_nonneg (abs_nonneg (Real.log c)) (show 0 ≤ (d:ℝ) by positivity)
  dsimp only [K]
  constructor <;> nlinarith only [hlo,hhi',h1,h2,h3]

#print axioms fixed_scale_entropy_remainder
end CriticalEntropy
