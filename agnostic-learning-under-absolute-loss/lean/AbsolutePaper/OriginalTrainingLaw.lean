import AbsolutePaper.BankAverage
import AbsolutePaper.RiskLearner
import AbsolutePaper.BankLaws
import AbsolutePaper.FiniteSideMeasurable
import AbsolutePaper.ArrivalLaw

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

noncomputable def prefixSeedLaw : Measure (PrefixSeeds n) :=
  Measure.pi fun t => uniformFinite (Seed (t.val+1))

instance prefixSeedLaw_probability : IsProbabilityMeasure (prefixSeedLaw (n:=n)) := by
  unfold prefixSeedLaw
  infer_instance

noncomputable def randomizedLearnerLaw (P : Measure (X×ℝ)) :
    Measure ((PrefixSeeds n)×(Fin n→X×ℝ)) :=
  prefixSeedLaw.prod (Measure.pi fun _ : Fin n => P)

instance randomizedLearner_probability (P : Measure (X×ℝ)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (randomizedLearnerLaw (n:=n) P) := by
  unfold randomizedLearnerLaw prefixSeedLaw
  infer_instance

noncomputable def actualTraining (w : BankSample (n+1) X) :
    (PrefixSeeds n)×(Fin n→X×ℝ) :=
  (fun t => pushSeed (extendPrefixPerm (sortedInArrival w.1.1 t)) (w.1.2 t (prefixSet w.1.1 t.val)),
   fun j => w.2 (w.1.1 j.castSucc))

theorem measurePreserving_actualTraining (P : Measure (X×ℝ)) [IsProbabilityMeasure P] :
    MeasurePreserving (actualTraining (X:=X) (n:=n)) (bankSampleLaw (n:=n) P)
      (randomizedLearnerLaw (n:=n) P) := by
  let K := uniformFinite (Equiv.Perm (Fin (n+1)))
  letI : IsProbabilityMeasure K := uniformFinite_probability
  have h := mark_bank_arrival_law P K (fun π t => prefixSet π t.val)
    (fun π t => pushSeed (extendPrefixPerm (sortedInArrival π t)))
  have hs : MeasurePreserving (fun z : Fin (n+1)→X×ℝ => fun i : Fin n => z i.castSucc)
      (Measure.pi fun _ : Fin (n+1) => P) (Measure.pi fun _ : Fin n => P) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X×ℝ) (Fin.last n)
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) (Fin.last n)
    have hp : MeasurePreserving (Prod.snd : (X×ℝ)×(Fin n→X×ℝ) → _) (P.prod (Measure.pi fun _ : Fin n => P))
        (Measure.pi fun _ : Fin n => P) := ⟨measurable_snd,by simp⟩
    simpa [MeasurableEquiv.piFinSuccAbove,Function.comp_def,Fin.succAbove_last] using hp.comp he
  have hm : MeasurePreserving (Prod.snd : (Equiv.Perm (Fin (n+1)))×PrefixSeeds n → _)
      (K.prod (prefixSeedLaw (n:=n))) prefixSeedLaw := ⟨measurable_snd,by simp⟩
  exact (hm.prod hs).comp h

theorem bankAverage_actual (f : F→X→ℝ) (R : ℝ) (w : BankSample (n+1) X) (x : X) :
    bankAverage f R w x = randomizedLearner f R (actualTraining w).1 (actualTraining w).2 x := by
  unfold bankAverage randomizedLearner
  simp only [Nat.cast_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [bankPrediction_as_arrival]
  rfl

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.measurePreserving_actualTraining
#print axioms AbsolutePAC.Risk.bankAverage_actual
