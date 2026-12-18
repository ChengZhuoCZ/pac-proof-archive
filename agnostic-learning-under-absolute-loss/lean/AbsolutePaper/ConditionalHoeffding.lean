import AbsolutePaper.HoeffdingScalar
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace AbsolutePAC.Risk
open MeasureTheory
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem convex_exp_chord (t z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Real.exp (t*z) ≤ 1+(Real.exp t-1)*z := by
  have hh := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
    (show 0 ≤ 1-z by linarith) hz (show 1-z+z=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hh
  rw [mul_comm t z]
  linarith

theorem unit_interval_conditional_hoeffding
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z : Ω → ℝ}
    (hZ : Integrable Z μ) (hb : ∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ Z ω ≤ 1)
    (t : ℝ)
    (hexp : Integrable (fun ω => Real.exp (t*Z ω)) μ)
    (hcent : Integrable (fun ω => Real.exp (t*(Z ω-(μ[Z|m]) ω))) μ) :
    ∀ᵐ ω ∂μ, (μ[(fun ω => Real.exp (t*(Z ω-(μ[Z|m]) ω)))|m]) ω ≤ Real.exp (t^2/8) := by
  let M := μ[Z|m]
  let c : ℝ := Real.exp t-1
  let g : Ω→ℝ := fun ω => Real.exp (t*Z ω)
  let h : Ω→ℝ := fun ω => 1+c*Z ω
  let f : Ω→ℝ := fun ω => Real.exp (-t*M ω)
  have hh : Integrable h μ := (integrable_const _).add (hZ.const_mul _)
  have hmono : μ[g|m] ≤ᵐ[μ] μ[h|m] := by
    apply condExp_mono hexp hh
    filter_upwards [hb] with ω hω
    exact convex_exp_chord t (Z ω) hω.1 hω.2
  have hE : μ[h|m] =ᵐ[μ] (fun ω => 1+c*M ω) := by
    have ha := condExp_add (integrable_const (μ:=μ) (1:ℝ)) (hZ.const_mul c) m
    have hc := condExp_mul_of_stronglyMeasurable_left (show StronglyMeasurable[m] (fun _ : Ω => c) from stronglyMeasurable_const)
      (hZ.const_mul c) hZ
    filter_upwards [ha,hc] with ω hω hω'
    change (μ[h|m]) ω = _
    change (μ[h|m]) ω = (μ[(fun _ => (1:ℝ))|m]) ω + (μ[(fun _ => c)*Z|m]) ω at hω
    rw [hω,hω',condExp_const hm]
    rfl
  have hbounds : ∀ᵐ ω ∂μ, 0 ≤ M ω ∧ M ω ≤ 1 := by
    have h₀ := condExp_mono (m:=m) (integrable_const (μ:=μ) (0:ℝ)) hZ (hb.mono fun ω hω => hω.1)
    have h₁ := condExp_mono (m:=m) hZ (integrable_const (μ:=μ) (1:ℝ)) (hb.mono fun ω hω => hω.2)
    rw [condExp_const hm] at h₀ h₁
    filter_upwards [h₀,h₁] with ω hω hω'
    exact ⟨hω,hω'⟩
  have he (ω : Ω) : Real.exp (t*(Z ω-M ω)) = f ω*g ω := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfg : Integrable (f*g) μ := hcent.congr (ae_of_all _ he)
  have hf : StronglyMeasurable[m] f := by
    apply Measurable.stronglyMeasurable
    exact ((stronglyMeasurable_condExp (m:=m) (μ:=μ) (f:=Z)).measurable.const_mul (-t)).exp
  have hOut := condExp_mul_of_stronglyMeasurable_left hf hfg hexp
  have heq : (fun ω => Real.exp (t*(Z ω-M ω))) = f*g := funext he
  rw [heq]
  filter_upwards [hOut,hmono,hE,hbounds] with ω ho hmo hae hω
  calc
    _ = f ω*(μ[g|m]) ω := ho
    _ ≤ f ω*(1+c*M ω) := mul_le_mul_of_nonneg_left (hmo.trans_eq hae) (Real.exp_pos _).le
    _ = (1-M ω)*Real.exp (-M ω*t)+M ω*Real.exp ((1-M ω)*t) := by
      unfold f c
      rw [show (1-M ω)*t = (-t*M ω)+t by ring,Real.exp_add]
      rw [show -M ω*t = -t*M ω by ring]
      ring
    _ ≤ _ := bernoulli_centered_exp_le hω.1 hω.2 t

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.unit_interval_conditional_hoeffding
