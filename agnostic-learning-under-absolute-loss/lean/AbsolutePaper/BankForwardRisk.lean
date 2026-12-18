import AbsolutePaper.CoupledForward
import AbsolutePaper.FixedPrefixMeasurable

namespace AbsolutePAC.Risk
open MeasureTheory
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}

theorem orderedLossDifference_as_query (f : F→X→ℝ) (R : ℝ) (g : F)
    (w : BankSample (n+1) X) (t : Fin (n+1)) (v : X×ℝ) :
    orderedLossDifference f R g t w.1 (orderedPrefix t (w.2 ∘ w.1.1)) v =
      |bankPrediction f R w.1.1 w.1.2 w.2 t v.1-v.2|-|f g v.1-v.2| := by
  unfold orderedLossDifference
  rw [bankPrediction_as_arrival] <;> rfl

theorem orderedLossDifference_expected (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ k, Measurable (empiricalData (m:=k) f))
    {R : ℝ} (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R)
    (hY : ∀ᵐ v ∂P, v.2 ∈ Set.Icc (-R) R)
    (g : F) (hg : Measurable (f g)) (w : BankSample (n+1) X) (t : Fin (n+1)) :
    (∫ v, orderedLossDifference f R g t w.1 (orderedPrefix t (w.2 ∘ w.1.1)) v ∂P) =
      populationRisk P (bankPrediction f R w.1.1 w.1.2 w.2 t)-populationRisk P (f g) := by
  let H := bankPrediction f R w.1.1 w.1.2 w.2 t
  let s := w.1.2 t (prefixSet w.1.1 t.val)
  let train := sortedTraining w.1.1 w.2 t
  have hHm : Measurable H := by
    change Measurable (fun x : X => prefixSeedPrediction f R s train x)
    exact measurable_prefixSeedPrediction_fixed (n:=t.val) f (hm (t.val+1)) R s train
  have hHb : ∀ x, H x ∈ Set.Icc (-R) R :=
    fun x => prefixSeedPrediction_bounded (n:=t.val) f hf s train x
  refine Eq.trans ?_ (populationRisk_difference P hHm hg hHb (hf g) hY)
  exact integral_congr_ae (ae_of_all _ (orderedLossDifference_as_query f R g w t))

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.orderedLossDifference_expected
