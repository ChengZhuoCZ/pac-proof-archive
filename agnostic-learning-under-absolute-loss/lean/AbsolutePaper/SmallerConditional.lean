import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

namespace AbsolutePAC.Risk
open MeasureTheory
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m₁ m₂ : MeasurableSpace Ω}

variable {D G : Ω → ℝ}

theorem condExp_tower_identify (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ mΩ) (hG : μ[D|m₂] =ᵐ[μ] G) (hi : Integrable G μ)
    (hg : StronglyMeasurable[m₁] G) :
    μ[D|m₁] =ᵐ[μ] G := by
  exact (condExp_condExp_of_le h₁₂ h₂).symm.trans
    ((condExp_congr_ae hG).trans (Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (h₁₂.trans h₂) hg hi)))

theorem condExp_tower_upper (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ mΩ) (hG : ∀ᵐ ω ∂μ, (μ[D|m₂]) ω ≤ c) :
    ∀ᵐ ω ∂μ, (μ[D|m₁]) ω ≤ c := by
  have h₁ := h₁₂.trans h₂
  have ha := condExp_condExp_of_le (f:=D) (μ:=μ) h₁₂ h₂
  have hc := condExp_mono (m:=m₁) (μ:=μ) integrable_condExp (integrable_const c) hG
  have hconst : μ[(fun _ : Ω => c)|m₁] = fun _ => c := condExp_const h₁ c
  filter_upwards [ha,hc] with ω hω hcω
  rwa [hconst,hω] at hcω

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.condExp_tower_identify
#print axioms AbsolutePAC.Risk.condExp_tower_upper
