import GapVariance
import Mathlib.Tactic.FieldSimp

namespace CriticalEntropy

theorem young_scalar {η A : ℝ} (hη : 0 < η) :
    A ≤ η+A^2/(4*η) := by
  have h : 0 < 4*η := by positivity
  have hh : A-η ≤ A^2/(4*η) := by
    apply (le_div_iff₀ h).mpr
    nlinarith [sq_nonneg (A-2*η)]
  linarith

theorem crossing_sqrt_bound {J L D : ℝ} (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (h : 4*L*(L-D) ≤ J) :
    L ≤ D+Real.sqrt J/2 := by
  have hs := Real.sqrt_nonneg J
  have hsq := Real.sq_sqrt hJ
  by_contra! hh
  have hP : 0 < L-D-Real.sqrt J/2 := by linarith
  have hQ : 0 < L-D+Real.sqrt J/2 := by linarith
  have h₁ := mul_pos hP hQ
  have h₂ := mul_nonneg hD (show 0 ≤ L-D by linarith)
  nlinarith

set_option maxHeartbeats 1500000 in
/-- Algebraic final step of the one-dimensional gap estimate. The four
hypotheses on gap, tail and crossing are the separate probabilistic steps. -/
theorem scalar_gap_from_moments {lam k u z G J L R : ℝ}
    (hlam : 0 < lam) (hu₀ : k ≤ u) (hu₁ : u ≤ k+1)
    (hJ : 0 ≤ J) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hVar : G ≤ J/2+(z-(k+1/2))^2)
    (hTail : |z-u| < 1/8 → G ≤ 4*J+2*(L+R))
    (hCL : 4*L*(L+z-k) ≤ J) (hCR : 4*R*(R+k+1-z) ≤ J) :
    G ≤ lam*(u-(k+1/2))^2+(25+128/lam)*(J+(z-u)^2) := by
  let D := |z-u|
  let U := |u-(k+1/2)|
  have hD : 0 ≤ D := abs_nonneg _
  have hU : 0 ≤ U := abs_nonneg _
  have hDsq : D^2 = (z-u)^2 := sq_abs _
  have hUsq : U^2 = (u-(k+1/2))^2 := sq_abs _
  rw [← hDsq, ← hUsq]
  have hBU : U ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlam' : 0 ≤ 128/lam := by positivity
  have hS : 0 ≤ J+D^2 := by positivity
  have hT : 0 ≤ lam*U^2 := by positivity
  by_cases hDlarge : 1/8 ≤ D
  · have htriangle : |z-(k+1/2)| ≤ D+U := by
      rw [show z-(k+1/2) = (z-u)+(u-(k+1/2)) by ring]
      exact abs_add_le _ _
    have hratio : |z-(k+1/2)| ≤ 5*D := by linarith
    have hsq : (z-(k+1/2))^2 ≤ 25*D^2 := by
      have hplus : 0 ≤ 5*D+|z-(k+1/2)| := by positivity
      nlinarith only [mul_nonneg (sub_nonneg.mpr hratio) hplus, sq_abs (z-(k+1/2))]
    nlinarith only [hVar,hsq,hT,hJ,mul_nonneg hlam' hS]
  · have hDsmall : D < 1/8 := lt_of_not_ge hDlarge
    have hG := hTail hDsmall
    by_cases hUsmall : U ≤ 1/4
    · have hu := abs_le.mp hUsmall
      have hz := abs_lt.mp hDsmall
      have hl' : 0 ≤ z-k-1/8 := by linarith [hu.1,hz.1]
      have hr' : 0 ≤ k+1-z-1/8 := by linarith [hu.2,hz.2]
      have hLm : L ≤ 2*J := by nlinarith only [hCL,sq_nonneg L,mul_nonneg hL hl']
      have hRm : R ≤ 2*J := by nlinarith only [hCR,sq_nonneg R,mul_nonneg hR hr']
      nlinarith only [hG,hLm,hRm,hT,hJ,sq_nonneg D,mul_nonneg hlam' hS]
    · have hUlarge : 1/4 < U := lt_of_not_ge hUsmall
      have hz₁ : -D ≤ z-u := neg_abs_le _
      have hz₂ : z-u ≤ D := le_abs_self _
      have hLC : 4*L*(L-D) ≤ J := by
        nlinarith only [hCL,mul_nonneg hL (show 0 ≤ z-k+D by linarith)]
      have hRC : 4*R*(R-D) ≤ J := by
        nlinarith only [hCR,mul_nonneg hR (show 0 ≤ k+1-z+D by linarith)]
      have hl' := crossing_sqrt_bound hJ hD hLC
      have hr' := crossing_sqrt_bound hJ hD hRC
      have hG' : G ≤ 4*J+4*D+2*Real.sqrt J := by linarith
      have hPar : 0 < lam/32 := by positivity
      have hY₁ := young_scalar (A := 4*D) hPar
      have hY₂ := young_scalar (A := 2*Real.sqrt J) hPar
      have hEq₁ : (4*D)^2/(4*(lam/32)) = (128/lam)*D^2 := by
        field_simp
        <;> ring
      have hEq₂ : (2*Real.sqrt J)^2/(4*(lam/32)) = (32/lam)*J := by
        rw [mul_pow, Real.sq_sqrt hJ]
        field_simp
        <;> ring
      rw [hEq₁] at hY₁
      rw [hEq₂] at hY₂
      have hUterm : lam/16 ≤ lam*U^2 := by
        have hs : 0 ≤ U + 1/4 := by positivity
        have hp := mul_nonneg (sub_nonneg.mpr hUlarge.le) hs
        have hh : (1:ℝ)/16 ≤ U^2 := by nlinarith only [hp]
        nlinarith only [mul_le_mul_of_nonneg_left hh hlam.le]
      have hCoeff : 0 ≤ 128/lam-32/lam := by
        rw [← sub_div]
        positivity
      nlinarith only [hG',hY₁,hY₂,hUterm,hJ,sq_nonneg D,mul_nonneg hCoeff hJ]

#print axioms scalar_gap_from_moments
end CriticalEntropy

open scoped BigOperators
namespace CriticalEntropy

theorem finite_gap_tail_point {ι : Type*} [Fintype ι] (P : FiniteLaw ι) (x : ι → ℤ)
    (k : ℤ) (y : ℤ) (hzc : |P.E (fun i => (x i:ℝ))-(k+1/2:ℝ)| ≤ 5/8) :
    gap k y ≤ 4*P.E (fun i => farPair y (x i)) + 2*(leftTail k y+rightTail (k+1) y) := by
  let z := P.E (fun i => (x i:ℝ))
  let c : ℝ := k+1/2
  let Y : ℝ := y
  let J := P.E (fun i => farPair y (x i))
  have hJ : 0 ≤ J := P.E_nonneg (fun i => farPair_nonneg _ _)
  have hl : 0 ≤ leftTail k y := le_max_left _ _
  have hr : 0 ≤ rightTail (k+1) y := le_max_left _ _
  by_cases hfar : 5/2 ≤ |Y-c|
  · have hcond := P.E_mono (fun i => farPair_sub_one y (x i))
    rw [P.E_sub,P.E_const,P.E_sq_center] at hcond
    have hV : 0 ≤ P.E (fun i => ((x i:ℝ)-z)^2) := P.E_nonneg (fun i => sq_nonneg _)
    have ht : |Y-c| ≤ |Y-z|+|z-c| := by
      rw [show Y-c = (Y-z)+(z-c) by ring]
      exact abs_add_le _ _
    have hrange : (3/4)*|Y-c| ≤ |Y-z| := by linarith
    have hs₁ : (9/16)*(Y-c)^2 ≤ (Y-z)^2 := by
      have hh : 0 ≤ |Y-z|+(3/4)*|Y-c| := by positivity
      rw [← sq_abs (Y-c), ← sq_abs (Y-z)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hrange) hh]
    have hs₂ : 1 ≤ (4/25)*(Y-c)^2 := by
      have hh : 0 ≤ |Y-c|+5/2 := by positivity
      rw [← sq_abs (Y-c)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hfar) hh]
    have hgap := gap_eq_sq k y
    change gap k y = (Y-c)^2-1/4 at hgap
    change P.E (fun i => ((x i:ℝ)-z)^2)+(Y-z)^2-1 ≤ J at hcond
    change gap k y ≤ 4*J+2*(leftTail k y+rightTail (k+1) y)
    nlinarith [sq_nonneg (Y-c)]
  · have hb := abs_lt.mp (lt_of_not_ge hfar)
    have hk₀ : k-2 < y := by
      have hh : (k:ℝ)-2 < y := by dsimp [Y,c] at hb; linarith [hb.1]
      exact_mod_cast hh
    have hk₁ : y < k+3 := by
      have hh : (y:ℝ) < (k:ℝ)+3 := by dsimp [Y,c] at hb; linarith [hb.2]
      exact_mod_cast hh
    have hc : y=k-1 ∨ y=k ∨ y=k+1 ∨ y=k+2 := by omega
    have hg : gap k y ≤ 2*(leftTail k y+rightTail (k+1) y) := by
      rcases hc with h | h | h | h <;> rw [h] <;>
        unfold gap leftTail rightTail <;> push_cast <;>
        ring_nf <;> norm_num
    linarith

theorem finite_gap_tail {ι : Type*} [Fintype ι] (P : FiniteLaw ι) (x : ι → ℤ)
    (k : ℤ) (u : ℝ) (hu₀ : (k:ℝ) ≤ u) (hu₁ : u ≤ k+1)
    (hZu : |P.E (fun i => (x i:ℝ))-u| < 1/8) :
    P.E (fun i => gap k (x i)) ≤ 4*P.E₂ (fun i j => farPair (x i) (x j)) +
      2*(P.E (fun i => leftTail k (x i))+P.E (fun i => rightTail (k+1) (x i))) := by
  let z := P.E (fun i => (x i:ℝ))
  let c : ℝ := k+1/2
  have huc : |u-c| ≤ 1/2 := abs_le.mpr ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
  have hzc : |z-c| ≤ 5/8 := by
    have ht : |z-c| ≤ |z-u|+|u-c| := by
      rw [show z-c = (z-u)+(u-c) by ring]
      exact abs_add_le _ _
    change |z-u| < 1/8 at hZu
    linarith
  have h := P.E_mono (fun i => finite_gap_tail_point P x k (x i) hzc)
  rw [P.E_add,P.E_smul,P.E_smul,P.E_add] at h
  exact h

#print axioms finite_gap_tail
end CriticalEntropy

open scoped BigOperators
namespace CriticalEntropy

theorem one_dimensional_finite_gap {ι : Type*} [Fintype ι] (P : FiniteLaw ι) (x : ι → ℤ)
    (k : ℤ) (u lam : ℝ) (hlam : 0 < lam) (hu₀ : (k:ℝ) ≤ u) (hu₁ : u ≤ k+1) :
    P.E (fun i => gap k (x i)) ≤ lam*(u-(k+1/2:ℝ))^2 + (25+128/lam)*
      (P.E₂ (fun i j => farPair (x i) (x j)) + (P.E (fun i => (x i:ℝ))-u)^2) := by
  apply scalar_gap_from_moments hlam hu₀ hu₁
    (P.E₂_nonneg (fun _ _ => farPair_nonneg _ _))
    (P.E_nonneg (fun _ => le_max_left _ _))
    (P.E_nonneg (fun _ => le_max_left _ _))
    (finite_variance_gap P x k) (finite_gap_tail P x k u hu₀ hu₁)
    (finite_crossing_left P x k)
  have hCross := finite_crossing_right P x (k+1)
  simp only [rightTail,Int.cast_add,Int.cast_one] at hCross
  simp only [Int.cast_add,Int.cast_one]
  nlinarith only [hCross]

#print axioms one_dimensional_finite_gap
end CriticalEntropy
