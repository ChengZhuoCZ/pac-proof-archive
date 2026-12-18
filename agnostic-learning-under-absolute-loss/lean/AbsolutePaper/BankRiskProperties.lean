import AbsolutePaper.BankAverage
import AbsolutePaper.BankLaws
import AbsolutePaper.PopulationRisk
import AbsolutePaper.RandomizedTrainingMeasurable
import AbsolutePaper.PartialLogFree
import AbsolutePaper.PopulationRates

namespace AbsolutePAC.Risk
open MeasureTheory
open scoped BigOperators NNReal
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}
  [MeasurableSpace (Fin (n+1))] [MeasurableSingletonClass (Fin (n+1))]
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))]
  [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]

noncomputable def paperBudget (R a : ℝ) (d k : ℕ) : ℝ :=
  localRiskBudget a R Partial.chainConstant d k

theorem paperBudget_eq (R a : ℝ) (d k : ℕ) :
    paperBudget R a d k =
      a+max (R-a) 0*(Partial.chainConstant*Real.sqrt (((k+1:ℕ):ℝ)*d))/(k+1:ℕ) := by
  have hs : 0 < (((k+1:ℕ):ℝ)) := by positivity
  have hr : 0 < Real.sqrt (((k+1:ℕ):ℝ)) := Real.sqrt_pos.mpr hs
  have hsq : Real.sqrt (((k+1:ℕ):ℝ)) * Real.sqrt (((k+1:ℕ):ℝ)) = ((k+1:ℕ):ℝ) := by
    rw [← pow_two,Real.sq_sqrt hs.le]
  have hrec : Real.sqrt (((k+1:ℕ):ℝ)) / ((k+1:ℕ):ℝ) =
      1 / Real.sqrt (((k+1:ℕ):ℝ)) :=
    (div_eq_div_iff hs.ne' hr.ne').mpr (by simpa using hsq)
  unfold paperBudget localRiskBudget
  rw [← Nat.cast_succ,Real.sqrt_div (Nat.cast_nonneg d),Real.sqrt_mul hs.le]
  have he : max (R-a) 0 * (Partial.chainConstant * (Real.sqrt (((k+1:ℕ):ℝ))*Real.sqrt (d:ℝ))) /
      ((k+1:ℕ):ℝ) =
      Partial.chainConstant * max (R-a) 0 * Real.sqrt (d:ℝ) *
        (Real.sqrt (((k+1:ℕ):ℝ)) / ((k+1:ℕ):ℝ)) := by ring
  rw [he,hrec]
  ring

theorem measurable_bankAverage (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ m, Measurable (empiricalData (m:=m) f)) (R : ℝ) :
    Measurable (fun w : BankSample (n+1) X×X => bankAverage f R w.1 w.2) := by
  have hp := (measurePreserving_actualTraining (n:=n) P).measurable
  have h : Measurable (fun w : BankSample (n+1) X×X => (actualTraining w.1,w.2)) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  simpa only [bankAverage_actual] using (measurable_randomized_training (n:=n) f hm R).comp h

theorem bank_prediction_range (f : F→X→ℝ) {R : ℝ}
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R) (w : BankSample (n+1) X) (j : Fin (n+1)) (x : X) :
    bankPrediction f R w.1.1 w.1.2 w.2 j x ∈ Set.Icc (-R) R :=
  prefixSeedPrediction_bounded f hf (w.1.2 j (prefixSet w.1.1 j.val)) (sortedTraining w.1.1 w.2 j) x

theorem bank_average_range (f : F→X→ℝ) {R : ℝ}
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R) (w : BankSample (n+1) X) (x : X) :
    bankAverage f R w x ∈ Set.Icc (-R) R := by
  simpa [bankAverage,Nat.cast_succ] using finite_average_in_Icc (fun j : Fin (n+1) =>
    bank_prediction_range f hf w j x)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.paperBudget_eq
#print axioms AbsolutePAC.Risk.measurable_bankAverage
#print axioms AbsolutePAC.Risk.bank_average_range
