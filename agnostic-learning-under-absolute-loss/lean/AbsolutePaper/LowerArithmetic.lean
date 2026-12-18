import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Lower

theorem confidence_from_testing {δ β : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (htest : 1-4*δ ≤ Real.sqrt (1-(1-β^2)^n)) :
    (3/(16*β^2))*Real.log (1/δ) ≤ n := by
  have hleft : 0 ≤ 1-4*δ := by linarith
  have htestSq := (Real.le_sqrt' (by linarith : 0 < 1-4*δ)).mp htest
  have hpow : (1-β^2)^n ≤ 8*δ := by nlinarith [sq_nonneg δ]
  have hb2 : 0 < 1-β^2 := by nlinarith
  have hlog := Real.log_le_log (pow_pos hb2 n) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hδ.ne'] at hlog
  have hδ16 : Real.log δ ≤ - Real.log (16:ℝ) := by
    have h := Real.log_le_log hδ hδ'
    rw [one_div,Real.log_inv] at h
    exact h
  have hlog8 : Real.log (8:ℝ) = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  have hlog16 : Real.log (16:ℝ) = 4*Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  rw [hlog8] at hlog
  rw [hlog16] at hδ16
  have hden : -Real.log (1-β^2) ≤ 4*β^2/3 := by
    have hb : 3/4 ≤ 1-β^2 := by nlinarith
    have hneg := Real.one_sub_inv_le_log_of_pos hb2
    have hinv : (1-β^2)⁻¹ - 1 = β^2/(1-β^2) := by
      field_simp [hb2.ne']
      <;> ring
    have hfrac : β^2/(1-β^2) ≤ 4*β^2/3 := by
      apply (div_le_iff₀ hb2).mpr
      have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*β^2/3 by positivity)
      nlinarith only [hmul]
    linarith
  have hm := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  rw [one_div,Real.log_inv]
  have hdiv : 0 < 16*β^2 := by positivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hdiv).mpr
  nlinarith only [hm,hlog,hδ16]

theorem dimension_from_correlation {d n : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (h : (3/32:ℝ) ≤ β*Real.sqrt ((n:ℝ)/d)) :
    (9/(1024*β^2))*d ≤ n := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdiv : 0 ≤ (n:ℝ)/d := div_nonneg (Nat.cast_nonneg _) hd'.le
  have hpos : 0 ≤ β * Real.sqrt ((n:ℝ)/d) :=
    mul_nonneg hβ.le (Real.sqrt_nonneg _)
  have hsq := mul_le_mul h h (by norm_num : 0 ≤ (3/32:ℝ)) hpos
  have hs : (9/1024:ℝ) ≤ β^2*((n:ℝ)/d) := by
    have hmul : β*Real.sqrt ((n:ℝ)/d)* (β*Real.sqrt ((n:ℝ)/d)) = β^2*((n:ℝ)/d) := by
      calc
        _ = β^2*(Real.sqrt ((n:ℝ)/d))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hdiv]
    rw [hmul] at hsq
    nlinarith only [hsq]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0 < 1024*β^2 by positivity)).mpr
  have hh := (le_div_iff₀ hd').mp (show 9/1024 ≤ (β^2*(n:ℝ))/d by
    rwa [mul_div_assoc] )
  nlinarith only [hh]

theorem lower_constants_join {R ε δ : ℝ} {d n : ℕ} (hR : 0 < R) (he : 0 < ε)
    (he' : ε ≤ R/24) (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hd : 0 < d)
    (hS : (3/32:ℝ) ≤ (12*ε/R)*Real.sqrt ((n:ℝ)/d))
    (hT : 1-4*δ ≤ Real.sqrt (1-(1-(12*ε/R)^2)^n)) :
    (1/32768:ℝ)*(R^2/ε^2)*((d:ℝ)+Real.log (1/δ)) ≤ n := by
  have hb0 : 0 < 12*ε/R := by positivity
  have hb1 : 12*ε/R ≤ 1/2 := (div_le_iff₀ hR).2 (by linarith)
  have H := dimension_from_correlation hd hb0 hS
  have G := confidence_from_testing hδ hδ' hb0 hb1 hT
  have HD : (R^2/ε^2)*(d:ℝ)/16384 ≤ n := by
    convert H using 1
    field_simp [hR.ne',he.ne'] <;> ring
  have HC : (R^2/ε^2)*Real.log (1/δ)/768 ≤ n := by
    convert G using 1
    field_simp [hR.ne',he.ne'] <;> ring
  have hlog : 0 ≤ Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hδ).2 (by linarith))
  have HP := mul_nonneg (div_nonneg (sq_nonneg R) (sq_nonneg ε)) hlog
  nlinarith only [HD,HC,HP]

end AbsolutePAC.Lower

#print axioms AbsolutePAC.Lower.confidence_from_testing
#print axioms AbsolutePAC.Lower.dimension_from_correlation

#print axioms AbsolutePAC.Lower.lower_constants_join
