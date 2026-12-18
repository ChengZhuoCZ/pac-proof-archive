import Mathlib.MeasureTheory.Constructions.Pi

namespace AbsolutePAC.Risk
open MeasureTheory
variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
  (Q : Measure A) (P : Measure Z) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]

/-- A fresh coordinate splits off from the entire observed environment and all other data. -/
theorem iid_fresh_split {n : ℕ} (t : Fin (n+1)) :
    MeasurePreserving
      (fun w : A×(Fin (n+1)→Z) => ((w.1,fun j => w.2 (t.succAbove j)),w.2 t))
      (Q.prod (Measure.pi fun _ : Fin (n+1) => P))
      ((Q.prod (Measure.pi fun _ : Fin n => P)).prod P) := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Z) t
  have hE : MeasurePreserving E (Measure.pi fun _ : Fin (n+1) => P)
      (P.prod (Measure.pi fun _ : Fin n => P)) :=
    measurePreserving_piFinSuccAbove (fun _ => P) t
  have hswap := (Measure.measurePreserving_swap (μ:=P) (ν:=Measure.pi fun _ : Fin n => P)).comp hE
  have h := (measurePreserving_prodAssoc Q (Measure.pi fun _ : Fin n => P) P).symm
    MeasurableEquiv.prodAssoc
  simpa [E,Function.comp_def,Prod.map,MeasurableEquiv.piFinSuccAbove] using
    h.comp ((MeasurePreserving.id Q).prod hswap)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.iid_fresh_split
