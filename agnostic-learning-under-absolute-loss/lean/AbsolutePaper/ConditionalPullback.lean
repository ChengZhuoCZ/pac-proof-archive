import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod

namespace AbsolutePAC.Risk
open MeasureTheory
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Pull a conditional expectation back to an independent product model, or through any
measure-preserving map. This proof uses only the defining set-integral identities. -/
theorem condExp_measurePreserving_pullback {e : Ω → E} (he : MeasurePreserving e μ ν)
    {m : MeasurableSpace E} (hm : m ≤ mE) {D : E → ℝ} (hD : Integrable D ν) :
    μ[D ∘ e|m.comap e] =ᵐ[μ] (ν[D|m]) ∘ e := by
  letI : MeasurableSpace E := mE
  let G := ν[D|m]
  have hG : Integrable G ν := integrable_condExp
  have he' : m.comap e ≤ mΩ := (MeasurableSpace.comap_mono hm).trans he.measurable.comap_le
  have hi := (he.integrable_comp hD.aestronglyMeasurable).mpr hD
  have hg := (he.integrable_comp hG.aestronglyMeasurable).mpr hG
  change μ[D ∘ e|m.comap e] =ᵐ[μ] G ∘ e
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq he' hi (fun _ _ _ => hg.integrableOn)
  · intro S hSm _
    obtain ⟨T,hT,rfl⟩ := hSm
    have hT' := hm T hT
    have hint (F : E→ℝ) (hF : Integrable F ν) :
        (∫ ω in e ⁻¹' T, (F ∘ e) ω ∂μ) = ∫ y in T, F y ∂ν := by
      rw [← integral_indicator (he.measurable hT'), ← integral_indicator hT']
      change (∫ ω, (T.indicator F) (e ω) ∂μ) = ∫ y, T.indicator F y ∂ν
      have hA : AEStronglyMeasurable (T.indicator F) (Measure.map e μ) := by
        rw [he.map_eq]
        exact (hF.indicator hT').aestronglyMeasurable
      rw [← he.map_eq]
      exact (integral_map he.measurable.aemeasurable hA).symm
    rw [hint G hG,hint D hD]
    exact setIntegral_condExp hm hD hT
  · have hGs : StronglyMeasurable[m] G := stronglyMeasurable_condExp
    exact (hGs.comp_measurable (comap_measurable e)).aestronglyMeasurable

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.condExp_measurePreserving_pullback
