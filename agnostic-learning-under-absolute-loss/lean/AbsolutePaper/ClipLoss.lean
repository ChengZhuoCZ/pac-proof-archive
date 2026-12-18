import AbsolutePaper.AbsolutePAC

namespace AbsolutePAC

def clipPrediction (R p : ℝ) : ℝ := max (-R) (min R p)

theorem clipPrediction_in_range {R : ℝ} (hR : 0 ≤ R) (p : ℝ) :
    clipPrediction R p ∈ Set.Icc (-R) R :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

/-- Interval clipping is harmless against every allowed label. -/
theorem abs_clipPrediction_le {R p y : ℝ} (hR : 0 ≤ R) (hy : y ∈ Set.Icc (-R) R) :
    |clipPrediction R p-y| ≤ |p-y| := by
  by_cases hlo : p < -R
  · have hmin : min R p ≤ -R := (min_le_right R p).trans hlo.le
    rw [clipPrediction,max_eq_left hmin]
    rw [abs_of_nonpos (sub_nonpos.mpr hy.1),abs_of_nonpos (sub_nonpos.mpr (hlo.le.trans hy.1))]
    linarith
  · by_cases hhi : R < p
    · rw [clipPrediction,min_eq_left hhi.le,max_eq_right (by linarith : -R ≤ R)]
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2),abs_of_nonneg (sub_nonneg.mpr (hy.2.trans hhi.le))]
      linarith
    · rw [clipPrediction,min_eq_right (le_of_not_gt hhi),max_eq_right (le_of_not_gt hlo)]

theorem clipPrediction_preserves_leaveOneOut {m : ℕ} {A : (Fin m→ℝ)→Fin m→ℝ}
    (hA : LeaveOneOut A) (R : ℝ) :
    LeaveOneOut (fun y i => clipPrediction R (A y i)) := by
  intro y i a
  exact congrArg (clipPrediction R) (hA y i a)

theorem abs_decomposition_clipped_label {R p y : ℝ} (hR : 0 ≤ R)
    (hp : p ∈ Set.Icc (-R) R) :
    |p-y| = |p-clipPrediction R y| + |y-clipPrediction R y| := by
  by_cases hlo : y < -R
  · rw [clipPrediction,max_eq_left ((min_le_right R y).trans hlo.le)]
    rw [abs_of_nonneg (sub_nonneg.mpr (hlo.le.trans hp.1)),
      abs_of_nonneg (sub_nonneg.mpr hp.1),abs_of_nonpos (sub_nonpos.mpr hlo.le)]
    ring
  · by_cases hhi : R < y
    · rw [clipPrediction,min_eq_left hhi.le,max_eq_right (by linarith : -R ≤ R)]
      rw [abs_of_nonpos (sub_nonpos.mpr (hp.2.trans hhi.le)),
        abs_of_nonpos (sub_nonpos.mpr hp.2),abs_of_nonneg (sub_nonneg.mpr hhi.le)]
      ring
    · rw [clipPrediction,min_eq_right (le_of_not_gt hhi),max_eq_right (le_of_not_gt hlo),sub_self,abs_zero,add_zero]

end AbsolutePAC

#print axioms AbsolutePAC.abs_clipPrediction_le
#print axioms AbsolutePAC.clipPrediction_preserves_leaveOneOut

#print axioms AbsolutePAC.abs_decomposition_clipped_label
