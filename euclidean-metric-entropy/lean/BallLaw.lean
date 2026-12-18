import FiniteMinimax
import Mathlib.Data.Fintype.Powerset
import ShellInfrastructure

namespace CriticalEntropy
open scoped BigOperators

private noncomputable def clip (A z : ℝ) : ℝ := min A (max 0 z)

private theorem clip_bounds {A : ℝ} (hA : 0 ≤ A) (z : ℝ) :
    0 ≤ clip A z ∧ clip A z ≤ A := by
  exact ⟨le_min hA (le_max_left _ _), min_le_left _ _⟩

private theorem clip_sq_le {A x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ A) (z : ℝ) :
    (x-clip A z)^2 ≤ (x-z)^2 := by
  unfold clip
  by_cases hz : z ≤ 0
  · rw [max_eq_left hz,min_eq_right (hx.trans hxa)]
    nlinarith [mul_nonneg hx (neg_nonneg.mpr hz), sq_nonneg z]
  · have hz' := le_of_lt (lt_of_not_ge hz)
    rw [max_eq_right hz']
    rcases le_total z A with hzA | hzA
    · rw [min_eq_right hzA]
    · rw [min_eq_left hzA]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hzA), sq_nonneg (z-A)]

variable {R I : Type} [Fintype R] [Nonempty R] [Fintype I]

theorem finite_ball_law (x : R → I → ℝ) {A S p : ℝ} (hA : 0 ≤ A)
    (hx : ∀ r i, 0 ≤ x r i ∧ x r i ≤ A)
    (hmass : ∀ μ : FiniteLaw R, ∃ z : I → ℝ, p ≤ μ.E
      (fun r => if (nL2 (fun i => x r i-z i))^2 ≤ S then 1 else 0)) :
    ∃ (Y : Type) (inst : Fintype Y), letI := inst;
      ∃ (y : Y → I → ℝ) (P : FiniteLaw Y),
      (∀ z i, |y z i| ≤ A) ∧
      ∀ r, p ≤ P.E (fun z => if (nL2 (fun i => x r i-y z i))^2 ≤ S then 1 else 0) := by
  classical
  let ball (w : I → ℝ) := Finset.univ.filter (fun r => (nL2 (fun i => x r i-w i))^2 ≤ S)
  let Feasible (s : Finset R) : Prop := ∃ w : I → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ A) ∧ ball w = s
  let Y := {s : Finset R // Feasible s}
  letI : Fintype Y := Fintype.ofFinite _
  let y (s : Y) := Classical.choose s.property
  have hy (s : Y) : (∀ i, 0 ≤ y s i ∧ y s i ≤ A) ∧ ball (y s) = s.val :=
    Classical.choose_spec s.property
  let a (r : R) (z : Y) : ℝ := if r ∈ z.val then 1 else 0
  have ha (μ : FiniteLaw R) : ∃ z : Y, p ≤ μ.E (fun r => a r z) := by
    obtain ⟨w,hw⟩ := hmass μ
    let w' := fun i => clip A (w i)
    have hsub : ball w ⊆ ball w' := by
      intro r hr
      dsimp only [ball] at hr ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine le_trans ?_ hr
      simp only [nL2_sq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      exact clip_sq_le (hx r i).1 (hx r i).2 (w i)
    refine ⟨⟨ball w',w',fun i => clip_bounds hA _,rfl⟩, hw.trans (μ.E_mono ?_)⟩
    intro r
    by_cases h : r ∈ ball w
    · have h' := hsub h
      have hh : (nL2 (fun i => x r i-w i))^2 ≤ S := by simpa [ball] using h
      change (if (nL2 (fun i => x r i-w i))^2 ≤ S then (1:ℝ) else 0) ≤
        if r ∈ ball w' then 1 else 0
      rw [if_pos hh, if_pos h']
    · have hh : ¬ (nL2 (fun i => x r i - w i))^2 ≤ S := by simpa [ball] using h
      simp only [hh, if_false, a]
      split <;> norm_num
  obtain ⟨P,hP⟩ := finiteMinimax a p ha
  refine ⟨Y, inferInstance, y, P, fun z i => ?_, fun r => ?_⟩
  · simpa only [abs_of_nonneg ((hy z).1 i).1] using ((hy z).1 i).2
  · have he (z : Y) : (r ∈ z.val) ↔ (nL2 (fun i => x r i-y z i))^2 ≤ S := by
      rw [← (hy z).2]
      simp [ball]
    simpa only [a, he] using hP r

#print axioms finite_ball_law
end CriticalEntropy
