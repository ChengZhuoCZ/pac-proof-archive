import AbsolutePaper.ForwardConditionalBridge
import AbsolutePaper.ConditionalPullback

namespace AbsolutePAC.Risk
open MeasureTheory

variable {Ω A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Z]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

theorem forward_conditioned_pullback (Q : Measure A) (P : Measure Z)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (e : Ω → A×(Fin (n+1)→Z))
    (he : MeasurePreserving e μ (Q.prod (Measure.pi fun _ : Fin (n+1) => P)))
    (t : Fin (n+1)) (d : (A×(Fin t.val→Z))×Z→ℝ) (hd : Measurable d)
    {B : ℝ} (hb : ∀ w, ‖d w‖ ≤ B) :
    μ[(fun w => d (((e w).1,orderedPrefix t (e w).2),(e w).2 t))|
      (forwardInfo (A:=A) (Z:=Z) t.val).comap e] =ᵐ[μ]
      (fun w => ∫ z, d (((e w).1,orderedPrefix t (e w).2),z) ∂P) := by
  let M := Q.prod (Measure.pi fun _ : Fin (n+1) => P)
  let D (w : A×(Fin (n+1)→Z)) := d ((w.1,orderedPrefix t w.2),w.2 t)
  have hD : Measurable D := (forward_current_adapted t d hd).mono (forwardInfo_le _) le_rfl
  have hi : Integrable D M := (integrable_const B).mono hD.aestronglyMeasurable
    (ae_of_all _ fun w => (hb ((w.1,orderedPrefix t w.2),w.2 t)).trans (le_abs_self _))
  exact (condExp_measurePreserving_pullback he (forwardInfo_le t.val) hi).trans
    (he.quasiMeasurePreserving.ae_eq_comp (forward_conditioned_current Q P t d hd hb))

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.forward_conditioned_pullback
