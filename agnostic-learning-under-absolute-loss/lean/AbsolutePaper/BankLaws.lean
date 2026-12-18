import AbsolutePaper.CoupledLearner
import AbsolutePaper.UniformFinite

namespace AbsolutePAC.Risk
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {n : ℕ}
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))]
  [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]

noncomputable def bankRowLaw (t : Fin (n+1)) :
    Measure (Finset (Fin (n+1)) → Seed (t.val+1)) :=
  Measure.pi fun _ => uniformFinite (Seed (t.val+1))

noncomputable def bankSampleLaw (P : Measure (X×ℝ)) : Measure (BankSample (n+1) X) :=
  ((uniformFinite (Equiv.Perm (Fin (n+1)))).prod (Measure.pi bankRowLaw)).prod
    (Measure.pi fun _ : Fin (n+1) => P)

instance bankSample_probability (P : Measure (X×ℝ)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (bankSampleLaw (n:=n) P) := by
  unfold bankSampleLaw bankRowLaw
  infer_instance

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.bankSample_probability
