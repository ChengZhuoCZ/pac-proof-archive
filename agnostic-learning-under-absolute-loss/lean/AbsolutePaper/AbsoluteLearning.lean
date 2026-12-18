import AbsolutePaper.DeterministicTransfer
import AbsolutePaper.UpperSampleSize
import AbsolutePaper.UpperFromExponential
import AbsolutePaper.RandomizedRiskProperties

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
attribute [local irreducible] deterministicLearner randomizedLearner populationRisk

section FiniteSeedStructures
variable {n : ℕ}

local instance (m : ℕ) : MeasurableSpace (Fin m) := ⊤
local instance (m : ℕ) : MeasurableSingletonClass (Fin m) := ⟨fun _ => trivial⟩
local instance (m : ℕ) : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤
local instance (m : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin m)) := ⟨fun _ => trivial⟩
local instance (m : ℕ) : MeasurableSpace (Seed m) := ⊤
local instance (m : ℕ) : MeasurableSingletonClass (Seed m) := ⟨fun _ => trivial⟩
local instance (m : ℕ) : Nonempty (Seed m) := ⟨(Equiv.refl _,fun _ => false)⟩

variable {F X : Type*} [Nonempty F] [MeasurableSpace X]

theorem chainConstant_nonneg : 0 ≤ Partial.chainConstant := by
  unfold Partial.chainConstant
  positivity

/-- Deterministic upper bound at exactly the half-gap `a = γ/2`, on an arbitrary
measurable input space. No fat dimension, gap or confidence parameter is used in
the learner itself. Lack of shattering for size d+1 is the relevant finite bound. -/
theorem deterministic_absolute_learning (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hfM : ∀ θ, Measurable (f θ)) (hm : ∀ k, Measurable (empiricalData (m:=k) f))
    (R : ℝ≥0) (hR : 0 < R) (hf : ∀ θ x, f θ x ∈ Set.Icc (-(R:ℝ)) R)
    (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-(R:ℝ)) R)
    {a : ℝ} (ha : 0 < a) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1)→X, ¬ Threshold.ListFatShatters f xs a)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    (Measure.pi (fun _ : Fin n => P)).real {z |
      (⨅ g, populationRisk P (f g)) + a +
      2*Partial.chainConstant*max ((R:ℝ)-a) 0*Real.sqrt ((d:ℝ)/(n+1:ℕ))+
      4*(R:ℝ)*Real.sqrt (2*Real.log (1/δ)/(n+1:ℕ)) <
      populationRisk P (deterministicLearner f R z)} ≤ δ := by
  have hp := measurable_deterministicLearner (n:=n) f hm R
  exact upper_from_exponential (Nat.succ_pos n) (show 0 < (R:ℝ) from hR)
    chainConstant_nonneg d hδ hδ' (fun z => populationRisk P (deterministicLearner f R z))
    (fun g => populationRisk P (f g)) (measurable_populationRisk P _ hp)
    (fun z => populationRisk_range P (hp.comp (measurable_const.prodMk measurable_id))
      (deterministicLearner_bounded f hf z) hY)
    (fun g _ hu => deterministic_population_mgf P f hm R hR hf hY ha d hfat g (hfM g) hu.le)

/-- The same bound for the paper's randomized rule; probability integrates its
genuine independent seeds as well as the iid training observations. -/
theorem randomized_absolute_learning (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hfM : ∀ θ, Measurable (f θ)) (hm : ∀ k, Measurable (empiricalData (m:=k) f))
    (R : ℝ≥0) (hR : 0 < R) (hf : ∀ θ x, f θ x ∈ Set.Icc (-(R:ℝ)) R)
    (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-(R:ℝ)) R)
    {a : ℝ} (ha : 0 < a) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1)→X, ¬ Threshold.ListFatShatters f xs a)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    (randomizedLearnerLaw (n:=n) P).real {w |
      (⨅ g, populationRisk P (f g)) + a +
      2*Partial.chainConstant*max ((R:ℝ)-a) 0*Real.sqrt ((d:ℝ)/(n+1:ℕ))+
      4*(R:ℝ)*Real.sqrt (2*Real.log (1/δ)/(n+1:ℕ)) <
      populationRisk P (randomizedLearner f R w.1 w.2)} ≤ δ := by
  let Q := randomizedLearnerLaw (n:=n) P
  let risk (w : (PrefixSeeds n)×(Fin n→X×ℝ)) :=
    populationRisk P (randomizedLearner f R w.1 w.2)
  let L (g : F) := populationRisk P (f g)
  have hr : Measurable risk := measurable_randomizedRisk (n:=n) P f hm R
  have hb (w : (PrefixSeeds n)×(Fin n→X×ℝ)) : risk w ∈ Set.Icc 0 (2*(R:ℝ)) :=
    randomizedRisk_bounded P f hm hf hY w.1 w.2
  have hmg (g : F) (t : ℝ) (ht : 0 < t) :
      mgf (fun w => ((n+1:ℕ):ℝ)*(risk w-L g)-
        ∑ k ∈ Finset.range (n+1),localRiskBudget a R Partial.chainConstant d k) Q t ≤
        Real.exp (8*((n+1:ℕ):ℝ)*(R:ℝ)^2*t^2) :=
    randomized_population_mgf (n:=n) P f hm R hR hf hY ha d hfat g (hfM g) ht.le
  exact upper_from_exponential (μ:=Q) (N:=n+1) (Nat.succ_pos n) (show 0 < (R:ℝ) from hR)
    chainConstant_nonneg d hδ hδ' risk L hr hb hmg

/-- Exact sample-size corollary for the deterministic rule. -/
theorem deterministic_absolute_sample_size (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hfM : ∀ θ, Measurable (f θ)) (hm : ∀ k, Measurable (empiricalData (m:=k) f))
    (R : ℝ≥0) (hR : 0 < R) (hf : ∀ θ x, f θ x ∈ Set.Icc (-(R:ℝ)) R)
    (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-(R:ℝ)) R)
    {a : ℝ} (ha : 0 < a) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1)→X, ¬ Threshold.ListFatShatters f xs a)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε)
    (hn : max (8*Partial.chainConstant^2) 64 * ((R:ℝ)^2/ε^2)*((d:ℝ)+Real.log (1/δ)) ≤ n) :
    (Measure.pi (fun _ : Fin n => P)).real {z |
      (⨅ g, populationRisk P (f g))+a+ε < populationRisk P (deterministicLearner f R z)} ≤ δ := by
  have h := deterministic_absolute_learning (n:=n) P f hfM hm R hR hf hY ha d hfat hδ hδ'
  have hh := sample_size_absorbs_remainder (show 0 < (R:ℝ) from hR) ha.le
    chainConstant_nonneg hε hδ hδ'.le hn
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro z hz
  change (⨅ g, populationRisk P (f g))+a+ε < populationRisk P (deterministicLearner f R z) at hz
  change (⨅ g, populationRisk P (f g)) + a +
      2*Partial.chainConstant*max ((R:ℝ)-a) 0*Real.sqrt ((d:ℝ)/(n+1:ℕ))+
      4*(R:ℝ)*Real.sqrt (2*Real.log (1/δ)/(n+1:ℕ)) <
      populationRisk P (deterministicLearner f R z)
  rw [Nat.cast_succ]
  linarith

/-- Exact sample-size corollary for the independent-seed rule. -/
theorem randomized_absolute_sample_size (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hfM : ∀ θ, Measurable (f θ)) (hm : ∀ k, Measurable (empiricalData (m:=k) f))
    (R : ℝ≥0) (hR : 0 < R) (hf : ∀ θ x, f θ x ∈ Set.Icc (-(R:ℝ)) R)
    (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-(R:ℝ)) R)
    {a : ℝ} (ha : 0 < a) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1)→X, ¬ Threshold.ListFatShatters f xs a)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε)
    (hn : max (8*Partial.chainConstant^2) 64 * ((R:ℝ)^2/ε^2)*((d:ℝ)+Real.log (1/δ)) ≤ n) :
    (randomizedLearnerLaw (n:=n) P).real {w |
      (⨅ g, populationRisk P (f g))+a+ε <
      populationRisk P (randomizedLearner f R w.1 w.2)} ≤ δ := by
  have h := randomized_absolute_learning (n:=n) P f hfM hm R hR hf hY ha d hfat hδ hδ'
  have hh := sample_size_absorbs_remainder (show 0 < (R:ℝ) from hR) ha.le
    chainConstant_nonneg hε hδ hδ'.le hn
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro w hw
  change (⨅ g, populationRisk P (f g))+a+ε <
    populationRisk P (randomizedLearner f R w.1 w.2) at hw
  change (⨅ g, populationRisk P (f g)) + a +
      2*Partial.chainConstant*max ((R:ℝ)-a) 0*Real.sqrt ((d:ℝ)/(n+1:ℕ))+
      4*(R:ℝ)*Real.sqrt (2*Real.log (1/δ)/(n+1:ℕ)) <
      populationRisk P (randomizedLearner f R w.1 w.2)
  rw [Nat.cast_succ]
  linarith

end FiniteSeedStructures
end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.deterministic_absolute_learning
#print axioms AbsolutePAC.Risk.randomized_absolute_learning

#print axioms AbsolutePAC.Risk.deterministic_absolute_sample_size
#print axioms AbsolutePAC.Risk.randomized_absolute_sample_size
