import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

namespace AbsolutePAC.Risk
open MeasureTheory

variable {X Y : Type*} [mX : MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def firstInfo : MeasurableSpace (X×Y) := MeasurableSpace.comap Prod.fst mX

set_option maxHeartbeats 1000000 in
theorem condExp_product_first (F : X×Y → ℝ) (hF : StronglyMeasurable F)
    (hi : Integrable F (μ.prod ν)) :
    (μ.prod ν)[F|firstInfo (X:=X) (Y:=Y)] =ᵐ[μ.prod ν]
      (fun w => ∫ y, F (w.1,y) ∂ν) := by
  let g (x : X) := ∫ y, F (x,y) ∂ν
  let q (w : X×Y) := g w.1
  have hg : StronglyMeasurable g := hF.integral_prod_right'
  have hp : MeasurePreserving (Prod.fst : X×Y→X) (μ.prod ν) μ := by
    exact ⟨measurable_fst,by simp⟩
  have hq : Integrable q (μ.prod ν) := (hp.integrable_comp hg.aestronglyMeasurable).mpr hi.integral_prod_left
  have hm : firstInfo (X:=X) (Y:=Y) ≤ (inferInstance : MeasurableSpace (X×Y)) := measurable_fst.comap_le
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hi (fun _ _ _ => hq.integrableOn)
  · intro S hS _
    obtain ⟨T,hT,rfl⟩ := hS
    have he : Prod.fst ⁻¹' T = T ×ˢ (Set.univ : Set Y) := by ext x; simp
    rw [he]
    have hFi : IntegrableOn F (T ×ˢ (Set.univ : Set Y)) (μ.prod ν) := hi.integrableOn
    have hqi : IntegrableOn q (T ×ˢ (Set.univ : Set Y)) (μ.prod ν) := hq.integrableOn
    rw [setIntegral_prod q hqi, setIntegral_prod F hFi]
    simp [q,g]
  ·
    have hg' : @Measurable (X×Y) ℝ (firstInfo (X:=X) (Y:=Y)) _ q :=
      hg.measurable.comp (comap_measurable Prod.fst)
    exact hg'.stronglyMeasurable.aestronglyMeasurable

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.condExp_product_first
