import AbsolutePaper.BankForwardRisk
import AbsolutePaper.BankLaws
import AbsolutePaper.ForwardPullback
import AbsolutePaper.IIDExposure

namespace AbsolutePAC.Risk
open MeasureTheory
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))]
  [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]

def arrivalOrder (p : BankSample (n+1) X) : BankSample (n+1) X :=
  (p.1,p.2 ∘ p.1.1)

theorem measurePreserving_arrivalOrder (P : Measure (X×ℝ)) [IsProbabilityMeasure P] :
    MeasurePreserving (arrivalOrder (n:=n) (X:=X)) (bankSampleLaw (n:=n) P)
      (bankSampleLaw (n:=n) P) := by
  let K := uniformFinite (Equiv.Perm (Fin (n+1)))
  let Q := K.prod (Measure.pi (fun i : Fin (n+1) => bankRowLaw i))
  letI : IsProbabilityMeasure Q := by dsimp [Q,K,bankRowLaw]; infer_instance
  change MeasurePreserving (arrivalOrder (n:=n) (X:=X))
    (Q.prod (Measure.pi fun _ : Fin (n+1) => P)) (Q.prod (Measure.pi fun _ : Fin (n+1) => P))
  apply MeasurePreserving.skew_product (f:=id) (g:=fun w z => z ∘ w.1) (MeasurePreserving.id Q)
  · have hh := (iid_random_permutation P K).measurable
    exact measurable_snd.comp (hh.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  · exact ae_of_all _ fun w => (iid_coordinate_permutation P w.1).map_eq

def bankForwardInfo (k : ℕ) : MeasurableSpace (BankSample (n+1) X) :=
  (forwardInfo (A:=BankAux (n+1)) (Z:=X×ℝ) (n:=n) k).comap arrivalOrder

theorem bankForwardInfo_mono : Monotone (bankForwardInfo (n:=n) (X:=X)) :=
  fun _ _ h => MeasurableSpace.comap_mono (forwardInfo_mono h)

theorem bankForwardInfo_le (P : Measure (X×ℝ)) [IsProbabilityMeasure P] (k : ℕ) :
    bankForwardInfo (n:=n) (X:=X) k ≤ (inferInstance : MeasurableSpace (BankSample (n+1) X)) :=
  (MeasurableSpace.comap_mono (forwardInfo_le k)).trans
    (measurePreserving_arrivalOrder (n:=n) P).measurable.comap_le

theorem adapted_bank_forward (f : F→X→ℝ)
    (hm : ∀ k, Measurable (empiricalData (m:=k) f)) (R : ℝ)
    (g : F) (hg : Measurable (f g)) (t : Fin (n+1)) :
    Measurable[bankForwardInfo (n:=n) (X:=X) (t.val+1)]
      (fun w : BankSample (n+1) X => bankLossDifference f R g w.1.1 w.1.2 w.2 t) := by
  have ha := (forward_current_adapted t (fun w => orderedLossDifference f R g t w.1.1 w.1.2 w.2)
    (measurable_orderedLossDifference f hm R g hg t)).comp
      (comap_measurable arrivalOrder)
  convert ha using 1
  funext w
  exact orderedLossDifference_of_bank f R g w.1.1 w.1.2 w.2 t

theorem actual_forward_conditional (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ k, Measurable (empiricalData (m:=k) f))
    {R : ℝ} (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R)
    (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-R) R)
    (g : F) (hg : Measurable (f g)) (t : Fin (n+1)) :
    condExp (bankForwardInfo (n:=n) (X:=X) t.val) (bankSampleLaw (n:=n) P)
      (fun w : BankSample (n+1) X => bankLossDifference f R g w.1.1 w.1.2 w.2 t)
        =ᵐ[bankSampleLaw (n:=n) P]
      (fun w : BankSample (n+1) X =>
        populationRisk P (bankPrediction f R w.1.1 w.1.2 w.2 t)-populationRisk P (f g)) := by
  let Q := (uniformFinite (Equiv.Perm (Fin (n+1)))).prod (Measure.pi (fun i : Fin (n+1) => bankRowLaw i))
  letI : IsProbabilityMeasure Q := by dsimp [Q,bankRowLaw]; infer_instance
  let d (w : (BankAux (n+1)×(Fin t.val→X×ℝ))×(X×ℝ)) :=
    orderedLossDifference f R g t w.1.1 w.1.2 w.2
  let μ := bankSampleLaw (n:=n) P
  have hd : Measurable d := measurable_orderedLossDifference f hm R g hg t
  have hb (w : (BankAux (n+1)×(Fin t.val→X×ℝ))×(X×ℝ)) : ‖d w‖ ≤ 2*R :=
    abs_le.mpr (orderedLossDifference_bound f R g hf t w.1.1 w.1.2 w.2)
  have he : MeasurePreserving (arrivalOrder (n:=n) (X:=X)) μ
      (Q.prod (Measure.pi fun _ : Fin (n+1) => P)) :=
    measurePreserving_arrivalOrder (n:=n) P
  have hCond := forward_conditioned_pullback Q P arrivalOrder he t d hd hb
  have hD : (fun w : BankSample (n+1) X =>
      d (((arrivalOrder w).1,orderedPrefix t (arrivalOrder w).2),(arrivalOrder w).2 t)) =
      (fun w : BankSample (n+1) X => bankLossDifference f R g w.1.1 w.1.2 w.2 t) :=
    funext fun w => (orderedLossDifference_of_bank f R g w.1.1 w.1.2 w.2 t).symm
  rw [hD] at hCond
  exact hCond.trans (ae_of_all _ fun w => orderedLossDifference_expected P f hm hf hY g hg w t)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.actual_forward_conditional
