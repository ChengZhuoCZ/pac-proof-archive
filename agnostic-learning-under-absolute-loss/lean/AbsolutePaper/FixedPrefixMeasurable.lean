import AbsolutePaper.RiskLearnerCore

namespace AbsolutePAC.Risk
open MeasureTheory
attribute [local irreducible] prefixSeedPrediction
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}

theorem measurable_prefixSeedPrediction_fixed (f : F→X→ℝ)
    (hm : Measurable (empiricalData (m:=n+1) f)) (R : ℝ)
    (u : Seed (n+1)) (z : Fin n→X×ℝ) :
    Measurable (fun x : X => prefixSeedPrediction f R u z x) := by
  have he : Measurable (fun x : X => (z,x)) := measurable_const.prodMk measurable_id
  have hp : Measurable (fun w : (Fin n→X×ℝ)×X => prefixSeedPrediction f R u w.1 w.2) :=
    measurable_prefixSeedPrediction (n:=n) f hm R u
  simpa only [Function.comp_apply] using hp.comp he

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.measurable_prefixSeedPrediction_fixed
