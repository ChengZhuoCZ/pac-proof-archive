import Mathlib.MeasureTheory.Constructions.Pi

namespace AbsolutePAC.Risk
open MeasureTheory

variable {I W : Type*} [MeasurableSpace I] [MeasurableSpace W]
  {n : ℕ} {V : Fin (n+1) → Type*} [∀ i, MeasurableSpace (V i)]

theorem reverse_isolate_row (K : Measure I) (P : Measure W) (Q : ∀ i, Measure (V i))
    [IsProbabilityMeasure K] [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)]
    (t : Fin (n+1)) :
    MeasurePreserving
      (fun p : (I×(∀ i,V i))×W =>
        (((p.2,fun j => p.1.2 (t.succAbove j)),p.1.1),p.1.2 t))
      ((K.prod (Measure.pi Q)).prod P)
      (((P.prod (Measure.pi fun j => Q (t.succAbove j))).prod K).prod (Q t)) := by
  let Qall := Measure.pi Q
  let Qothers := Measure.pi fun j => Q (t.succAbove j)
  have hs := measurePreserving_piFinSuccAbove Q t
  have hswapRow := (Measure.measurePreserving_swap (μ:=Q t) (ν:=Qothers)).comp hs
  have h₁ := Measure.measurePreserving_swap (μ:=K.prod Qall) (ν:=P)
  have h₂ := (measurePreserving_prodAssoc P K Qall).symm MeasurableEquiv.prodAssoc
  have h₃ := (MeasurePreserving.id (P.prod K)).prod hswapRow
  have h₄ := (measurePreserving_prodAssoc (P.prod K) Qothers (Q t)).symm
    MeasurableEquiv.prodAssoc
  have h₅ := (measurePreserving_prodAssoc P K Qothers).prod (MeasurePreserving.id (Q t))
  have h₆ := ((MeasurePreserving.id P).prod
    (Measure.measurePreserving_swap (μ:=K) (ν:=Qothers))).prod (MeasurePreserving.id (Q t))
  have h₇ := ((measurePreserving_prodAssoc P Qothers K).symm MeasurableEquiv.prodAssoc).prod
    (MeasurePreserving.id (Q t))
  simpa [Function.comp_def,Prod.map,Prod.swap,MeasurableEquiv.piFinSuccAbove]
    using h₇.comp (h₆.comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))))

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.reverse_isolate_row
