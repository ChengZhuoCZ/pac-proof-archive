import AbsolutePaper.WeightedExperiments
import AbsolutePaper.RiskCorrelation
import AbsolutePaper.FiniteSeed

open scoped BigOperators
open MeasureTheory
namespace AbsolutePAC.Lower

def SampleData (I : Type*) (n : ℕ) := Fin n → I × Bool

noncomputable def labelSample {I : Type*} {n : ℕ} (s : I → Bool) (x : Fin n → I) :
    SampleData I n := fun j => (x j,s (x j))

noncomputable def clip (R v : ℝ) : ℝ := max (-R) (min R v)

theorem clip_bounded {R : ℝ} (hR : 0 ≤ R) (v : ℝ) : clip R v ∈ Set.Icc (-R) R := by
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_abs_le {R : ℝ} (hR : 0 ≤ R) (v : ℝ) (s : Bool) :
    |clip R v-R*sign s| ≤ |v-R*sign s| := by
  have b := clip_bounded hR v
  by_cases hv : -R ≤ v
  · by_cases hv' : v ≤ R
    · simp [clip,min_eq_right hv',max_eq_right hv]
    · have h : R < v := lt_of_not_ge hv'
      rw [show clip R v = R by simp [clip,min_eq_left h.le,max_eq_right (by linarith : -R ≤ R)]]
      cases s <;> simp [sign,abs_of_nonneg (show 0 ≤ R+R by linarith),abs_of_nonneg (show 0 ≤ v+R by linarith),abs_of_nonneg (show 0 ≤ v-R by linarith)] <;> linarith
  · have h : v < -R := lt_of_not_ge hv
    rw [show clip R v = -R by simp [clip,min_eq_right (by linarith : v ≤ R),max_eq_left h.le]]
    cases s <;> simp [sign,abs_of_nonpos (show -R-R ≤ 0 by linarith),abs_of_nonpos (show v+R ≤ 0 by linarith),abs_of_nonpos (show v-R ≤ 0 by linarith)] <;> linarith

theorem uniformAbsRisk_clip {I : Type*} [Fintype I] {R : ℝ} (hR : 0 ≤ R) (s : I → Bool) (h : I → ℝ) :
    uniformAbsRisk R s (fun i => clip R (h i)) ≤ uniformAbsRisk R s h := by
  unfold uniformAbsRisk
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => clip_abs_le hR _ _)) (by positivity)

def HardGood {J K : Type*} [Fintype J] [Fintype K] (R b w a ε : ℝ)
    (h : J × K → ℝ) (s : J × K → Bool) : Prop :=
  ∀ (θ : J → Bool) (t : J × K → Bool),
    uniformAbsRisk R s h ≤ uniformAbsRisk R s (hardValue b w θ t)+a+ε

theorem hardGood_clip {J K : Type*} [Fintype J] [Fintype K] {R b w a ε : ℝ}
    (hR : 0 ≤ R) {h : J × K → ℝ} {s : J × K → Bool} (hG : HardGood R b w a ε h s) :
    HardGood R b w a ε (fun i => clip R (h i)) s :=
  fun θ t => (uniformAbsRisk_clip hR s h).trans (hG θ t)

#print axioms hardGood_clip
end AbsolutePAC.Lower
