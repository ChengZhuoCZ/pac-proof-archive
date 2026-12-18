import AbsolutePaper.OriginalTrainingLaw
import AbsolutePaper.GenericLossMeasurable

namespace AbsolutePAC.Risk
open MeasureTheory
open scoped BigOperators
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}
  [MeasurableSpace (Fin (n+1))] [MeasurableSingletonClass (Fin (n+1))]
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))]
  [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]

theorem measurable_randomized_training (f : F→X→ℝ) (hm : ∀ m, Measurable (empiricalData (m:=m) f))
    (R : ℝ) :
    Measurable (fun w : ((PrefixSeeds n)×(Fin n→X×ℝ))×X => randomizedLearner f R w.1.1 w.1.2 w.2) := by
  classical
  let p (u : PrefixSeeds n) (w : (Fin n→X×ℝ)×X) : ℝ :=
    randomizedLearner f R u w.1 w.2
  have hp (u : PrefixSeeds n) : Measurable (p u) := measurable_randomizedLearner f hm R u
  exact measurable_curried_finite p hp

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.measurable_randomized_training
