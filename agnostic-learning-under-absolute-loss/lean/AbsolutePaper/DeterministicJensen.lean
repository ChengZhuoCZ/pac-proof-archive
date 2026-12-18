import AbsolutePaper.DeterministicSeedMean
import AbsolutePaper.RandomizedTrainingMeasurable
import AbsolutePaper.BankRiskProperties
import AbsolutePaper.RiskJensen
import AbsolutePaper.BoundedRisk
import AbsolutePaper.FiniteJensenMGF
import AbsolutePaper.UniformProduct

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}
  [MeasurableSpace (Fin (n+1))] [MeasurableSingletonClass (Fin (n+1))]
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))]
  [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]

attribute [local irreducible] randomizedLearner deterministicLearner

theorem deterministic_risk_le_seed_mean (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ m, Measurable (empiricalData (m:=m) f)) (R : ℝ≥0)
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-(R:ℝ)) R) (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-(R:ℝ)) R)
    (z : Fin n→X×ℝ) :
    populationRisk P (deterministicLearner f R z) ≤
      (∑ s : PrefixSeeds n,populationRisk P (randomizedLearner f R s z))/Fintype.card (PrefixSeeds n) := by
  have hp (s : PrefixSeeds n) : Measurable (randomizedLearner f R s z) := by
    have he : Measurable (fun x : X => (z,x)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_apply] using (measurable_randomizedLearner f hm R s).comp he
  have hI (s : PrefixSeeds n) := absolute_integrable_of_range P (hp s) (randomizedLearner_bounded f hf s z) hY
  have h := absolute_risk_finite_average P
    (fun (s : PrefixSeeds n) (v : X×ℝ) => randomizedLearner f R s z v.1) Prod.snd
    (fun s => (hp s).comp measurable_fst) measurable_snd hI
  simp only [populationRisk, deterministicLearner_is_seed_mean f hf z]
  exact h

/-- Jensen transfer from the actual independent-seed learner law to its pointwise mean. -/
theorem deterministic_mgf_le_randomized (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ m, Measurable (empiricalData (m:=m) f)) (R : ℝ≥0)
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-(R:ℝ)) R) (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-(R:ℝ)) R)
    (g : F) (hg : Measurable (f g)) (b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    mgf (fun w : Fin n→X×ℝ => ((n+1:ℕ):ℝ)*
      (populationRisk P (deterministicLearner f R w)-populationRisk P (f g))-b)
      (Measure.pi (fun _ : Fin n => P)) u ≤
    mgf (fun w : (PrefixSeeds n)×(Fin n→X×ℝ) => ((n+1:ℕ):ℝ)*
      (populationRisk P (randomizedLearner f R w.1 w.2)-populationRisk P (f g))-b)
      (randomizedLearnerLaw P) u := by
  let Z := Fin n→X×ℝ
  let Q := Measure.pi fun _ : Fin n => P
  let C : ℝ := (n+1:ℕ)
  let g₀ := populationRisk P (f g)
  let R₀ (z : Z) := populationRisk P (deterministicLearner f R z)
  let R₁ (w : PrefixSeeds n×Z) := populationRisk P (randomizedLearner f R w.1 w.2)
  let E₀ (z : Z) := C*(R₀ z-g₀)-b
  let E₁ (w : PrefixSeeds n×Z) := C*(R₁ w-g₀)-b
  have hn : 0 ≤ C := Nat.cast_nonneg _
  have hp (z : Z) (s : PrefixSeeds n) : Measurable (randomizedLearner f R s z) :=
    (measurable_randomizedLearner f hm R s).comp (measurable_const.prodMk measurable_id)
  have hq (z : Z) : Measurable (deterministicLearner f R z) :=
    (measurable_deterministicLearner f hm R).comp (measurable_const.prodMk measurable_id)
  have hR₀ (z : Z) : R₀ z ∈ Set.Icc 0 (2*(R:ℝ)) :=
    populationRisk_range P (hq z) (deterministicLearner_bounded f hf z) hY
  have hR₁ (w : PrefixSeeds n×Z) : R₁ w ∈ Set.Icc 0 (2*(R:ℝ)) :=
    populationRisk_range P (hp w.2 w.1) (randomizedLearner_bounded f hf w.1 w.2) hY
  have hg₀ : g₀ ∈ Set.Icc 0 (2*(R:ℝ)) := populationRisk_range P hg (hf g) hY
  have hlin (z : Z) : E₀ z ≤ (∑ s : PrefixSeeds n,E₁ (s,z))/Fintype.card (PrefixSeeds n) := by
    have h := deterministic_risk_le_seed_mean P f hm R hf hY z
    change R₀ z ≤ (∑ s : PrefixSeeds n,R₁ (s,z))/Fintype.card (PrefixSeeds n) at h
    have hj := mul_le_mul_of_nonneg_left h hn
    unfold E₀ E₁
    simp only [mul_sub,sub_sub,finite_average_affine]
    exact sub_le_sub_right hj _
  have hE₀ : Measurable E₀ :=
    (((measurable_populationRisk P _ (measurable_deterministicLearner f hm R)).sub_const g₀).const_mul C).sub_const b
  have hE₁ : Measurable E₁ :=
    (((measurable_populationRisk P _ (measurable_randomized_training f hm R)).sub_const g₀).const_mul C).sub_const b
  have hbound {r : ℝ} (hr : r ∈ Set.Icc 0 (2*(R:ℝ))) : |C*(r-g₀)-b| ≤ C*(2*(R:ℝ))+|b| := by
    have ha : |r-g₀| ≤ 2*(R:ℝ) := by
      rw [abs_le]
      constructor <;> linarith [hr.1,hr.2,hg₀.1,hg₀.2]
    calc
      |C*(r-g₀)-b| ≤ |C*(r-g₀)|+|b| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (C*(r-g₀)) (-b)
      _ ≤ C*(2*(R:ℝ))+|b| := by rw [abs_mul,abs_of_nonneg hn]; gcongr
  have hI₀ : Integrable (fun z => Real.exp (u*E₀ z)) Q :=
    exp_mul_integrable_of_abs_bound hE₀.aemeasurable (ae_of_all _ fun z => hbound (hR₀ z)) u
  have hI₁ : Integrable (fun w => Real.exp (u*E₁ w)) (prefixSeedLaw.prod Q) :=
    exp_mul_integrable_of_abs_bound hE₁.aemeasurable (ae_of_all _ fun w => hbound (hR₁ w)) u
  change mgf E₀ Q u ≤ mgf E₁ (prefixSeedLaw.prod Q) u
  have hQ : prefixSeedLaw (n:=n) = uniformFinite (PrefixSeeds n) := uniform_product
  rw [hQ] at hI₁ ⊢
  exact mgf_le_of_finite_mean Q E₀ E₁ hu hI₀ hI₁ hlin

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.deterministic_mgf_le_randomized
