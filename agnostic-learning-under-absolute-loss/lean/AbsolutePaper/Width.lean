import AbsolutePaper.Threshold
namespace AbsolutePAC.Threshold

open Set MeasureTheory
open scoped BigOperators

variable {I F : Type*} [DecidableEq I] [Fintype I] [Nonempty F] [Fintype F]

noncomputable def finiteEnvelope (v : F → I → ℝ) (a : ℝ) (σ : I → Bool) (t : ℝ) : ℝ :=
  ⨆ f, ∑ i, score (σ i) a (v f i) t

theorem finiteEnvelope_attained (v : F → I → ℝ) (a : ℝ) (σ : I → Bool) (t : ℝ) :
    ∃ f : F, finiteEnvelope v a σ t = ∑ i, score (σ i) a (v f i) t := by
  obtain ⟨f,_,hf⟩ := Finset.exists_max_image Finset.univ
    (fun f : F => ∑ i, score (σ i) a (v f i) t) Finset.univ_nonempty
  refine ⟨f, le_antisymm (ciSup_le fun g => hf g (Finset.mem_univ _)) ?_⟩
  exact le_ciSup (Set.finite_range (fun f : F => ∑ i : I, score (σ i) a (v f i) t)).bddAbove f

theorem finiteEnvelope_integrable (v : F → I → ℝ) {R a : ℝ} (ha : 0 < a) (σ : I → Bool) :
    IntegrableOn (finiteEnvelope v a σ) (Icc (-R+a) (R-a)) := by
  let ν := volume.restrict (Icc (-R+a) (R-a))
  have hfin : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  letI : IsFiniteMeasure ν := hfin
  have hmeas : Measurable (finiteEnvelope v a σ) := by
    apply Measurable.iSup
    intro f
    apply Finset.measurable_sum
    intro i hi
    have he : score (σ i) a (v f i) =
        fun t => (matchSet (σ i) a (v f i)).indicator (fun _ => (2 : ℝ)) t - 1 :=
      funext (score_eq (σ i) ha (v f i))
    rw [he]
    exact (measurable_const.indicator (matchSet_measurable _ _ _)).sub measurable_const
  change Integrable _ ν
  apply (integrable_const (Fintype.card I : ℝ)).mono' hmeas.aestronglyMeasurable
  apply ae_of_all
  intro t
  obtain ⟨f,hf⟩ := finiteEnvelope_attained v a σ t
  rw [hf, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i, |score (σ i) a (v f i) t| := Finset.abs_sum_le_sum_abs _ _
    _ = Fintype.card I := by
      have hh (i : I) : |score (σ i) a (v f i) t| = 1 := by
        unfold score
        split <;> norm_num
      simp [hh]

theorem single_scale_finite (v : F → I → ℝ) {R a B : ℝ}
    (ha : 0 < a) (haR : a ≤ R) (hv : ∀ f i, v f i ∈ Icc (-R) R)
    (ht : ∀ t ∈ Icc (-R+a) (R-a), ∀ g : (I → Bool) → F,
      (∑ σ, ∑ i, partialScore (σ i) (cut a (v (g σ) i) t)) ≤
        (Fintype.card (I → Bool) : ℝ) * B) :
    (∑ σ : I → Bool, AbsolutePAC.support Finset.univ v σ) /
      Fintype.card (I → Bool) ≤ Fintype.card I * a + (R-a)*B := by
  classical
  apply single_scale_from_envelope v ha haR hv (finiteEnvelope v a)
  · exact finiteEnvelope_integrable v ha
  · intro σ f t _
    exact le_ciSup (Set.finite_range (fun f : F => ∑ i : I, score (σ i) a (v f i) t)).bddAbove f
  · intro t hmem
    choose g hg using fun σ => finiteEnvelope_attained v a σ t
    simp_rw [hg]
    exact ht t hmem g

end AbsolutePAC.Threshold

#print axioms AbsolutePAC.Threshold.single_scale_finite

namespace AbsolutePAC.Threshold

open Set MeasureTheory
open scoped BigOperators

variable {I F : Type*} [DecidableEq I] [Fintype I] [Nonempty F]

theorem support_range_bounded (v : F → I → ℝ) {R : ℝ}
    (hv : ∀ f i, v f i ∈ Icc (-R) R) (σ : I → Bool) :
    BddAbove (Set.range fun f => ∑ i, AbsolutePAC.signReal (σ i) * v f i) := by
  refine ⟨Fintype.card I * R, ?_⟩
  rintro _ ⟨f,rfl⟩
  have hi (i : I) : AbsolutePAC.signReal (σ i) * v f i ≤ R := by
    have hL := (hv f i).1
    have hU := (hv f i).2
    cases h : σ i <;> simp [AbsolutePAC.signReal,h] <;> linarith
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hi i)
  simpa [nsmul_eq_mul] using h

theorem single_scale_of_partial_bound (v : F → I → ℝ) {R a B : ℝ}
    (ha : 0 < a) (haR : a ≤ R) (hv : ∀ f i, v f i ∈ Icc (-R) R)
    (ht : ∀ t ∈ Icc (-R+a) (R-a), ∀ g : (I → Bool) → F,
      (∑ σ, ∑ i, partialScore (σ i) (cut a (v (g σ) i) t)) ≤
        (Fintype.card (I → Bool) : ℝ) * B) :
    (∑ σ : I → Bool, AbsolutePAC.support Finset.univ v σ) /
      Fintype.card (I → Bool) ≤ Fintype.card I * a + (R-a)*B := by
  classical
  letI : Nonempty (I → Bool) := ⟨fun _ => false⟩
  have hc : 0 < (Fintype.card (I → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_forall_pos_le_add
  intro ε he
  have hnear (σ : I → Bool) : ∃ f : F, AbsolutePAC.support Finset.univ v σ - ε <
      ∑ i, AbsolutePAC.signReal (σ i) * v f i := by
    apply exists_lt_of_lt_ciSup
    change AbsolutePAC.support Finset.univ v σ - ε < AbsolutePAC.support Finset.univ v σ
    linarith
  choose f hf using hnear
  let vp (σ : I → Bool) (i : I) := v (f σ) i
  have hfinite : (∑ σ : I → Bool, AbsolutePAC.support Finset.univ vp σ) /
      Fintype.card (I → Bool) ≤ Fintype.card I * a + (R-a)*B :=
    single_scale_finite vp ha haR (fun s i => hv (f s) i)
      (fun t ht' g => ht t ht' (f ∘ g))
  have hcompare (σ : I → Bool) : AbsolutePAC.support Finset.univ v σ ≤
      AbsolutePAC.support Finset.univ vp σ + ε := by
    have h := le_ciSup (support_range_bounded vp (fun s i => hv (f s) i) σ) σ
    change (∑ i, AbsolutePAC.signReal (σ i) * v (f σ) i) ≤
      AbsolutePAC.support Finset.univ vp σ at h
    linarith [hf σ]
  have hs := Finset.sum_le_sum
    (s := (Finset.univ : Finset (I → Bool))) (fun σ _ => hcompare σ)
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  apply (div_le_iff₀ hc).2
  have hfinite' := (div_le_iff₀ hc).1 hfinite
  nlinarith only [hs,hfinite']

end AbsolutePAC.Threshold

#print axioms AbsolutePAC.Threshold.single_scale_of_partial_bound
