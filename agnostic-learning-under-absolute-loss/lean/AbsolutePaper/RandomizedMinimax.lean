import AbsolutePaper.EndpointMinimax

namespace AbsolutePAC
open MeasureTheory
open scoped BigOperators

variable {F Ω : Type*} [Nonempty F] [MeasurableSpace Ω] {m : ℕ}

theorem endpoint_regret_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 ≤ R) (v : F→Fin m→ℝ)
    (A : Ω→(Fin m→ℝ)→Fin m→ℝ)
    (hM : ∀ y i, Measurable (fun ω => A ω y i))
    (hB : ∀ ω y i, A ω y i ∈ Set.Icc (-R) R)
    (s : Fin m→Bool) :
    Integrable (fun ω => regret v (A ω) (endpointLabels R s)) μ := by
  let y := endpointLabels R s
  have hy (i : Fin m) : y i ∈ Set.Icc (-R) R := by
    cases h : s i <;> simp [y,endpointLabels,h,hR,neg_nonpos.mpr hR] <;> linarith
  have hi (i : Fin m) : Integrable (fun ω => |A ω y i-y i|) μ := by
    have h := continuous_abs.measurable.comp ((hM y i).sub_const (y i))
    refine (integrable_const (2*R)).mono' h.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_abs,abs_le]
    constructor <;> linarith [(hB ω y i).1,(hB ω y i).2,(hy i).1,(hy i).2]
  exact (integrable_finset_sum _ (fun i _ => hi i)).sub (integrable_const _)

/-- An arbitrary independently randomized leave-one-out rule has an endpoint
labeling with expected regret at least the width. Clipping its output justifies
the interval hypothesis and is loss-improving for the endpoint labels. -/
theorem randomized_worstcase_ge_width (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (v : F→Fin m→ℝ) (hf : ∀ f i, v f i ∈ Set.Icc (-R) R)
    (A : Ω→(Fin m→ℝ)→Fin m→ℝ) (hA : ∀ ω, LeaveOneOut (A ω))
    (hM : ∀ y i, Measurable (fun ω => A ω y i))
    (hB : ∀ ω y i, A ω y i ∈ Set.Icc (-R) R) :
    ∃ s : Fin m→Bool, width v ≤ ∫ ω, regret v (A ω) (endpointLabels R s) ∂μ := by
  letI : Nonempty (Fin m→Bool) := ⟨fun _ => false⟩
  have hc : 0 < (Fintype.card (Fin m→Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : (∑ _r : Fin m→Bool, width v) =
      ∑ r : Fin m→Bool, support Finset.univ v r := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold width
    field_simp
  have hω (ω : Ω) : (∑ _r : Fin m→Bool, width v) ≤
      ∑ r : Fin m→Bool, regret v (A ω) (endpointLabels R r) := by
    rw [hw]
    apply mean_endpoint_regret_lower v hf (fun i r => A ω (endpointLabels R r) i)
    intro i r b
    have h : endpointLabels R (Function.update r i b) =
        Function.update (endpointLabels R r) i (if b then R else -R) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [endpointLabels]
      · simp [endpointLabels,Function.update_of_ne hj]
    rw [h,hA ω]
  have hI (s : Fin m→Bool) := endpoint_regret_integrable μ R hR v A hM hB s
  have hh := integral_mono (integrable_const (μ:=μ) (∑ _r : Fin m→Bool,width v))
    (integrable_finset_sum Finset.univ (fun r _ => hI r)) hω
  rw [integral_const,measureReal_univ_eq_one,one_smul,
    integral_finset_sum Finset.univ (fun r _ => hI r)] at hh
  obtain ⟨s,_,hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hh
  exact ⟨s,hs⟩

end AbsolutePAC

#print axioms AbsolutePAC.randomized_worstcase_ge_width
