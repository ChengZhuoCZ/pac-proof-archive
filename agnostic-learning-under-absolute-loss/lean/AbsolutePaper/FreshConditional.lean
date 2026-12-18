import AbsolutePaper.ProductConditional

namespace AbsolutePAC.Risk
open MeasureTheory
variable {Ω X Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Ω} {Q : Measure X} {P : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] [IsProbabilityMeasure P]

/-- Conditioning on the observed part of a measure-preserving product representation
integrates the unobserved coordinate, without any standard-Borel requirement. -/
theorem condExp_fresh_coord {e : Ω → X×Y}
    (he : MeasurePreserving e μ (Q.prod P)) (D : X×Y → ℝ)
    (hD : StronglyMeasurable D) (hi : Integrable D (Q.prod P)) :
    μ[D ∘ e|MeasurableSpace.comap (Prod.fst ∘ e) inferInstance] =ᵐ[μ]
      (fun ω => ∫ y, D ((e ω).1,y) ∂P) := by
  let g (x : X) := ∫ y, D (x,y) ∂P
  let G (w : X×Y) := g w.1
  have hg : StronglyMeasurable g := hD.integral_prod_right'
  have hG : StronglyMeasurable G := hg.comp_measurable measurable_fst
  have hGint : Integrable G (Q.prod P) := by
    have hp : MeasurePreserving (Prod.fst : X×Y→X) (Q.prod P) Q :=
      ⟨measurable_fst,by simp⟩
    exact (hp.integrable_comp hg.aestronglyMeasurable).mpr hi.integral_prod_left
  have hj := (he.integrable_comp hD.aestronglyMeasurable).mpr hi
  have hk := (he.integrable_comp hG.aestronglyMeasurable).mpr hGint
  have hm : MeasurableSpace.comap (Prod.fst ∘ e) (inferInstance : MeasurableSpace X) ≤ mΩ :=
    (measurable_fst.comp he.measurable).comap_le
  change μ[D ∘ e|MeasurableSpace.comap (Prod.fst ∘ e) inferInstance] =ᵐ[μ] G ∘ e
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hj (fun _ _ _ => hk.integrableOn)
  · intro S hS _
    obtain ⟨T,hT,rfl⟩ := hS
    let U := (Prod.fst : X×Y→X) ⁻¹' T
    have hU : MeasurableSet U := measurable_fst hT
    have hU' : @MeasurableSet (X×Y) (firstInfo (X:=X) (Y:=Y)) U := ⟨T,hT,rfl⟩
    have h1 : (∫ ω, ((U.indicator G) ∘ e) ω ∂μ) =
        ∫ w, U.indicator G w ∂(Q.prod P) := by
      rw [← he.map_eq]
      exact (integral_map he.measurable.aemeasurable
        (hG.indicator hU).aestronglyMeasurable).symm
    have h2 : (∫ ω, ((U.indicator D) ∘ e) ω ∂μ) =
        ∫ w, U.indicator D w ∂(Q.prod P) := by
      rw [← he.map_eq]
      exact (integral_map he.measurable.aemeasurable
        (hD.indicator hU).aestronglyMeasurable).symm
    change (∫ ω in e ⁻¹' U, (G ∘ e) ω ∂μ) = ∫ ω in e ⁻¹' U, (D ∘ e) ω ∂μ
    rw [← integral_indicator (he.measurable hU), ← integral_indicator (he.measurable hU)]
    change (∫ ω, ((U.indicator G) ∘ e) ω ∂μ) = ∫ ω, ((U.indicator D) ∘ e) ω ∂μ
    rw [h1,h2,integral_indicator hU,integral_indicator hU]
    calc
      (∫ w in U, G w ∂(Q.prod P)) =
          ∫ w in U, ((Q.prod P)[D|firstInfo (X:=X) (Y:=Y)]) w ∂(Q.prod P) :=
        integral_congr_ae ((condExp_product_first D hD hi).symm.filter_mono ae_restrict_le)
      _ = _ := setIntegral_condExp measurable_fst.comap_le hi hU'
  · exact (hg.measurable.comp (comap_measurable (Prod.fst ∘ e))).stronglyMeasurable.aestronglyMeasurable

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.condExp_fresh_coord
