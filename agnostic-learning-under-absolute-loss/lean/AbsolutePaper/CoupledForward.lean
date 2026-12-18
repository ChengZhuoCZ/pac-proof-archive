import AbsolutePaper.CoupledLearner
import AbsolutePaper.ForwardConditionalBridge
import AbsolutePaper.GenericLossMeasurable
import AbsolutePaper.PopulationRisk

namespace AbsolutePAC.Risk
open MeasureTheory
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}

abbrev BankAux (N : ℕ) := (Equiv.Perm (Fin N)) × MarkBank N

noncomputable def orderedLossDifference (f : F→X→ℝ) (R : ℝ) (g : F)
    (t : Fin (n+1)) (a : BankAux (n+1)) (z : Fin t.val→X×ℝ) (y : X×ℝ) : ℝ :=
  let U := pushSeed (extendPrefixPerm (sortedInArrival a.1 t)) (a.2 t (prefixSet a.1 t.val))
  |prefixSeedPrediction f R U z y.1-y.2| - |f g y.1-y.2|

theorem orderedLossDifference_of_bank (f : F→X→ℝ) (R : ℝ) (g : F)
    (π : Equiv.Perm (Fin (n+1))) (B : MarkBank (n+1)) (W : Fin (n+1)→X×ℝ) (t : Fin (n+1)) :
    bankLossDifference f R g π B W t =
      orderedLossDifference f R g t (π,B) (orderedPrefix t (W ∘ π)) (W (π t)) := by
  simp only [bankLossDifference,bankPrediction_as_arrival,orderedLossDifference,orderedPrefix,
    Function.comp_apply]
  rfl

variable [MeasurableSpace (BankAux (n+1))] [MeasurableSingletonClass (BankAux (n+1))]

theorem measurable_orderedLossDifference (f : F→X→ℝ)
    (hm : ∀ k, Measurable (empiricalData (m:=k) f)) (R : ℝ)
    (g : F) (hg : Measurable (f g)) (t : Fin (n+1)) :
    Measurable (fun w : (BankAux (n+1)×(Fin t.val→X×ℝ))×(X×ℝ) =>
      orderedLossDifference f R g t w.1.1 w.1.2 w.2) := by
  classical
  let p (a : BankAux (n+1)) (w : (Fin t.val→X×ℝ)×X) :=
    prefixSeedPrediction f R
      (pushSeed (extendPrefixPerm (sortedInArrival a.1 t)) (a.2 t (prefixSet a.1 t.val))) w.1 w.2
  have hp (a : BankAux (n+1)) : Measurable (p a) :=
    measurable_prefixSeedPrediction f (hm (t.val+1)) R _
  exact measurable_finite_loss_difference p hp (f g) hg

theorem orderedLossDifference_bound (f : F→X→ℝ) (R : ℝ) (g : F)
    (h : ∀ θ x, f θ x ∈ Set.Icc (-R) R)
    (t : Fin (n+1)) (a : BankAux (n+1)) (z : Fin t.val→X×ℝ) (y : X×ℝ) :
    orderedLossDifference f R g t a z y ∈ Set.Icc (-(2*R)) (2*R) := by
  let u := pushSeed (extendPrefixPerm (sortedInArrival a.1 t)) (a.2 t (prefixSet a.1 t.val))
  exact absolute_loss_difference_bound (prefixSeedPrediction_bounded f h u z y.1) (h g y.1)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.orderedLossDifference_of_bank
#print axioms AbsolutePAC.Risk.measurable_orderedLossDifference
#print axioms AbsolutePAC.Risk.orderedLossDifference_bound
