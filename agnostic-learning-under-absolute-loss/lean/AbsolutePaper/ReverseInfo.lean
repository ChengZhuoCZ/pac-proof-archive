import AbsolutePaper.BankReverseMean
import AbsolutePaper.FiniteSideMeasurable
import AbsolutePaper.ExposureSpace

namespace AbsolutePAC.Risk
open MeasureTheory Set
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {N : ℕ}
  [MeasurableSpace (Fin N)] [MeasurableSingletonClass (Fin N)] [MeasurableSpace (Equiv.Perm (Fin N))]
  [MeasurableSingletonClass (Equiv.Perm (Fin N))]
  [∀ t : Fin N, MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin N, MeasurableSingletonClass (Seed (t.val+1))]

def reverseData (ω : BankSample N X) (t : Fin N) : Fin N × (Finset (Fin N) → Seed (t.val+1)) :=
  (ω.1.1 t,ω.1.2 t)

def reverseInfo (k : ℕ) : MeasurableSpace (BankSample N X) :=
  exposureInfo Prod.snd reverseData (fun i => N-k ≤ i.val)

theorem reverseInfo_mono : Monotone (reverseInfo (N:=N) (X:=X)) :=
  fun _ _ h => exposureInfo_mono Prod.snd reverseData (fun _ hi => (Nat.sub_le_sub_left h N).trans hi)

theorem reverseInfo_le (k : ℕ) : reverseInfo (N:=N) (X:=X) k ≤ (inferInstance : MeasurableSpace (BankSample N X)) := by
  apply exposureInfo_le measurable_snd
  intro i
  exact ((measurable_of_countable fun π : Equiv.Perm (Fin N) => π i).comp
    (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))

theorem measurable_bankRowLoss_W (f : F→X→ℝ)
    (hm : ∀ k, Measurable (empiricalData (m:=k) f))
    {R : ℝ} (g : F) (hg : Measurable (f g)) (t : Fin N) (π : Equiv.Perm (Fin N))
    (row : Finset (Fin N) → Seed (t.val+1)) :
    Measurable (fun w : Fin N→X×ℝ => bankRowLoss f R g w t π row) := by
  have h₁ : Measurable (fun w : Fin N→X×ℝ => sortedTraining π w t) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (sortedPrefix π t.isLt.le j).val)
  have h₂ : Measurable (fun w : Fin N→X×ℝ => w (π t)) := measurable_pi_apply (π t)
  have hp := (measurable_prefixSeedPrediction f (hm (t.val+1)) R
    (row (prefixSet π t.val))).comp (h₁.prodMk (measurable_fst.comp h₂))
  exact (continuous_abs.measurable.comp (hp.sub (measurable_snd.comp h₂))).sub
    (continuous_abs.measurable.comp ((hg.comp (measurable_fst.comp h₂)).sub (measurable_snd.comp h₂)))

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.reverseInfo_mono
#print axioms AbsolutePAC.Risk.reverseInfo_le
#print axioms AbsolutePAC.Risk.measurable_bankRowLoss_W
