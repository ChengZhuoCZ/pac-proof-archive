import AbsolutePaper.CoupledLearner

namespace AbsolutePAC.Risk
open scoped BigOperators
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {N : ℕ}

noncomputable def bankAverage (f : F→X→ℝ) (R : ℝ) (w : BankSample N X) (x : X) : ℝ :=
  (∑ j : Fin N,bankPrediction f R w.1.1 w.1.2 w.2 j x)/N

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.bankAverage
