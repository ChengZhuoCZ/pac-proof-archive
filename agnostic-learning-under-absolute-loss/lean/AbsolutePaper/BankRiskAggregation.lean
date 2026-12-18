import AbsolutePaper.BankRiskProperties
import AbsolutePaper.FixedPrefixMeasurable

namespace AbsolutePAC.Risk
open MeasureTheory
open scoped BigOperators
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {N : ℕ}

theorem bank_average_risk_le (P : Measure (X×ℝ)) [IsProbabilityMeasure P] (hN : 0 < N)
    (f : F→X→ℝ) (hm : ∀ m, Measurable (empiricalData (m:=m) f))
    {R : ℝ} (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R)
    (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-R) R) (w : BankSample N X) :
    (N:ℝ)*populationRisk P (bankAverage f R w) ≤
      ∑ j : Fin N, populationRisk P (bankPrediction f R w.1.1 w.1.2 w.2 j) := by
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hm' (j : Fin N) : Measurable (bankPrediction f R w.1.1 w.1.2 w.2 j) :=
    measurable_prefixSeedPrediction_fixed (n:=j.val) f (hm (j.val+1)) R
      (w.1.2 j (prefixSet w.1.1 j.val)) (sortedTraining w.1.1 w.2 j)
  have hb (j : Fin N) (x : X) :
      bankPrediction f R w.1.1 w.1.2 w.2 j x ∈ Set.Icc (-R) R :=
    prefixSeedPrediction_bounded f hf (w.1.2 j (prefixSet w.1.1 j.val)) (sortedTraining w.1.1 w.2 j) x
  have hJ := absolute_risk_finite_average P
    (fun (j : Fin N) (z : X×ℝ) => bankPrediction f R w.1.1 w.1.2 w.2 j z.1) Prod.snd
    (fun j => (hm' j).comp measurable_fst) measurable_snd
    (fun j => absolute_integrable_of_range P (hm' j) (hb j) hY)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  apply (le_div_iff₀' hN').mp
  simpa only [bankAverage,populationRisk,Fintype.card_fin] using hJ

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.bank_average_risk_le
