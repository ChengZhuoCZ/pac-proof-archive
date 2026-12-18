import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Risk

noncomputable def bernDen (p t : ℝ) := 1-p+p*Real.exp t
noncomputable def tiltedMean (p t : ℝ) := p*Real.exp t/bernDen p t
noncomputable def hoeffdingDeficit (p t : ℝ) := t^2/8 - Real.log (bernDen p t) + p*t

theorem bernDen_pos {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) : 0 < bernDen p t := by
  unfold bernDen
  by_cases h : p = 0
  · simp [h]
  · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos (lt_of_le_of_ne hp (Ne.symm h)) (Real.exp_pos t))

theorem bernDen_deriv (p t : ℝ) : HasDerivAt (bernDen p) (p*Real.exp t) t := by
  change HasDerivAt (fun x => (1-p)+p*Real.exp x) (p*Real.exp t) t
  exact (zero_add (p*Real.exp t)) ▸
    (hasDerivAt_const t (1-p)).add ((Real.hasDerivAt_exp t).const_mul p)

theorem tiltedMean_deriv {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) :
    HasDerivAt (tiltedMean p) (tiltedMean p t * (1-tiltedMean p t)) t := by
  have hN := (Real.hasDerivAt_exp t).const_mul p
  have hd := bernDen_pos hp hp' t
  convert hN.div (bernDen_deriv p t) hd.ne' using 1
  · unfold tiltedMean
    field_simp
    ring

theorem hoeffdingDeficit_deriv {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) :
    HasDerivAt (hoeffdingDeficit p) (t/4-tiltedMean p t+p) t := by
  have hd := bernDen_pos hp hp' t
  have h := (((hasDerivAt_id t).pow 2).div_const 8).sub ((bernDen_deriv p t).log hd.ne')
  have hh := h.add ((hasDerivAt_id t).const_mul p)
  convert hh using 1
  unfold tiltedMean
  simp only [id_eq]
  ring

theorem hoeffdingDeficit_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) :
    0 ≤ hoeffdingDeficit p t := by
  let G := hoeffdingDeficit p
  let G' (x : ℝ) := x/4-tiltedMean p x+p
  have hG (x : ℝ) : HasDerivAt G (G' x) x := hoeffdingDeficit_deriv hp hp' x
  have hg : deriv G = G' := funext fun x => (hG x).deriv
  have hG' (x : ℝ) : HasDerivAt G'
      (1/4-tiltedMean p x*(1-tiltedMean p x)) x := by
    simpa [G'] using (((hasDerivAt_id x).div_const 4).sub (tiltedMean_deriv hp hp' x)).add_const p
  have hcv : ConvexOn ℝ Set.univ G := by
    apply convexOn_univ_of_deriv2_nonneg (fun x => (hG x).differentiableAt)
    · rw [hg]
      exact fun x => (hG' x).differentiableAt
    · intro x
      change 0 ≤ deriv (deriv G) x
      rw [hg,(hG' x).deriv]
      nlinarith only [sq_nonneg (tiltedMean p x-1/2)]
  have h0 : G 0 = 0 := by
    have he : bernDen p 0 = 1 := by simp [bernDen]
    simp [G,hoeffdingDeficit,he]
  have h'0 : G' 0 = 0 := by
    have he : bernDen p 0 = 1 := by simp [bernDen]
    simp [G',tiltedMean,he]
  have hg0 := hG 0
  rw [h'0] at hg0
  rcases lt_trichotomy t 0 with h | rfl | h
  · have hh := hcv.slope_le_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ 0) h hg0
    rw [slope_def_field,h0] at hh
    have hm := (div_le_iff₀ (show 0 < 0-t by linarith)).mp hh
    simpa using (show 0 ≤ G t by linarith)
  · exact h0.ge
  · have hh := hcv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ t) h hg0
    rw [slope_def_field,h0] at hh
    have hm := (le_div_iff₀ (show 0 < t-0 by linarith)).mp hh
    simpa using (show 0 ≤ G t by linarith)

theorem bernoulli_centered_exp_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℝ) :
    (1-p)*Real.exp (-p*t)+p*Real.exp ((1-p)*t) ≤ Real.exp (t^2/8) := by
  have h := hoeffdingDeficit_nonneg hp hp' t
  unfold hoeffdingDeficit at h
  have hl : Real.log (bernDen p t) - p*t ≤ t^2/8 := by linarith
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_sub,Real.exp_log (bernDen_pos hp hp' t)] at he
  have hh : (1-p)*Real.exp (-p*t)+p*Real.exp ((1-p)*t) =
      bernDen p t/Real.exp (p*t) := by
    rw [show -p*t = 0-p*t by ring,show (1-p)*t = t-p*t by ring,
      Real.exp_sub,Real.exp_sub,Real.exp_zero,bernDen]
    ring
  exact hh.le.trans he

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.bernoulli_centered_exp_le
