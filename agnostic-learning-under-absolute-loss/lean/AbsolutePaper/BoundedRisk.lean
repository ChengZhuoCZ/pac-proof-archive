import AbsolutePaper.ConditionalHoeffding
import AbsolutePaper.ConditionalProduct

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem condExp_real_affine {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Y : Ω→ℝ} (hY : Integrable Y μ) (a b : ℝ) :
    μ[(fun x => a*Y x+b)|m] =ᵐ[μ] (fun x => a*(μ[Y|m]) x+b) := by
  have he := condExp_mul_of_stronglyMeasurable_left
    (show StronglyMeasurable[m] (fun _ : Ω => a) from stronglyMeasurable_const)
    (hY.const_mul a) hY
  have he' := condExp_add (hY.const_mul a) (integrable_const (μ:=μ) b) m
  filter_upwards [he,he'] with x hx hx'
  change (μ[(fun x => a*Y x+b)|m]) x =
    (μ[(fun _ => a)*Y|m]) x + (μ[(fun _ => b)|m]) x at hx'
  rw [hx',hx,condExp_const hm]
  rfl

theorem exp_mul_integrable_of_abs_bound {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {B : ℝ} (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) (t : ℝ) :
    Integrable (fun ω => Real.exp (t*X ω)) μ := by
  apply (integrable_const (Real.exp (|t| * B))).mono'
  · exact ((hX.const_mul t).exp).aestronglyMeasurable
  · filter_upwards [hB] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _))

theorem condExp_range {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Y : Ω→ℝ} (hY : Integrable Y μ) {a b : ℝ}
    (h : ∀ᵐ x ∂μ, a ≤ Y x ∧ Y x ≤ b) :
    ∀ᵐ x ∂μ, a ≤ (μ[Y|m]) x ∧ (μ[Y|m]) x ≤ b := by
  have ha := condExp_mono (m:=m) (integrable_const (μ:=μ) a) hY (h.mono (fun _ h => h.1))
  have hb := condExp_mono (m:=m) hY (integrable_const (μ:=μ) b) (h.mono (fun _ h => h.2))
  rw [condExp_const hm] at ha hb
  filter_upwards [ha,hb] with x ha hb
  exact ⟨ha,hb⟩

theorem conditional_hoeffding_symmetric_interval {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Z : Ω→ℝ} (hZ : Integrable Z μ) {B : ℝ} (hB : 0 < B)
    (hb : ∀ᵐ ω ∂μ, -B ≤ Z ω ∧ Z ω ≤ B) (t : ℝ) :
    ∀ᵐ ω ∂μ, (μ[(fun z => Real.exp (t*(Z z-(μ[Z|m]) z)))|m]) ω ≤
      Real.exp (B^2*t^2/2) := by
  let W : Ω→ℝ := fun x => ((2*B)⁻¹)*Z x + 1/2
  let M := μ[Z|m]
  let MW := μ[W|m]
  let t' := 2*B*t
  have h2 : 0 < 2*B := by linarith
  have hW : Integrable W μ := (hZ.const_mul _).add (integrable_const _)
  have hw : ∀ᵐ x ∂μ, 0 ≤ W x ∧ W x ≤ 1 := by
    filter_upwards [hb] with x hx
    have he : W x = (Z x+B)/(2*B) := by
      unfold W
      field_simp
      <;> ring
    rw [he]
    exact ⟨div_nonneg (by linarith [hx.1]) h2.le,
      (div_le_one h2).mpr (by linarith [hx.2])⟩
  have hMW : ∀ᵐ x ∂μ, 0 ≤ MW x ∧ MW x ≤ 1 := condExp_range hm hW hw
  have hA : MW =ᵐ[μ] (fun x => ((2*B)⁻¹)*M x+1/2) :=
    condExp_real_affine hm hZ _ _
  have hi := exp_mul_integrable_of_abs_bound hW.aemeasurable
    (hw.mono fun _ h => abs_le.mpr ⟨by linarith [h.1],h.2⟩) t'
  have hMWm : AEMeasurable MW μ := (stronglyMeasurable_condExp.mono hm).aemeasurable
  have hcenter := exp_mul_integrable_of_abs_bound (B:=1) (hW.aemeasurable.sub hMWm)
    ((hw.and hMW).mono fun x h => abs_le.mpr ⟨by linarith [h.1.1,h.2.2],by linarith [h.1.2,h.2.1]⟩) t'
  have h := unit_interval_conditional_hoeffding hm hW hw t' hi hcenter
  have he : (fun z => Real.exp (t'*(W z-MW z))) =ᵐ[μ]
      (fun z => Real.exp (t*(Z z-M z))) := by
    filter_upwards [hA] with z hz
    rw [hz]
    congr 1
    unfold t' W
    field_simp
    <;> ring
  have hEq := condExp_congr_ae (m:=m) he
  filter_upwards [hEq,h] with z heq hz
  rw [← heq]
  convert hz using 1
  unfold t'
  ring

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.conditional_hoeffding_symmetric_interval
