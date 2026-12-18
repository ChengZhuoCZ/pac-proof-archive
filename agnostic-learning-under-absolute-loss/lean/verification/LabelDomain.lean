import AbsolutePaper

/- An independent check of the domain in the empirical measurability hypothesis.
The paper works with labels in the closed interval. Lean also allows the empirical
objective to be evaluated on arbitrary real labels. The two hypotheses agree. -/

namespace AbsolutePAC.Risk

open MeasureTheory
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {m : ℕ}

theorem empiricalData_measurable_iff_on_interval (f : F → X → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R) :
    Measurable (empiricalData (m := m) f) ↔
    Measurable (fun w : Fin m → X × Set.Icc (-R) R =>
      empiricalData f (fun i => ((w i).1, ((w i).2 : ℝ)))) := by
  constructor
  · intro h
    apply h.comp (f := fun w : Fin m → X × Set.Icc (-R) R =>
      fun i => ((w i).1, ((w i).2 : ℝ)))
    exact measurable_pi_lambda _ fun i =>
      (measurable_pi_apply i).fst.prodMk (measurable_pi_apply i).snd.subtype_val
  intro hm
  let C (z : Fin m → X × ℝ) (i : Fin m) : X × Set.Icc (-R) R :=
    ((z i).1, ⟨clipPrediction R (z i).2, clipPrediction_in_range hR _⟩)
  have hclip (i : Fin m) : Measurable (fun z : Fin m → X × ℝ => clipPrediction R (z i).2) :=
    measurable_const.max (measurable_const.min (measurable_pi_apply i).snd)
  have hC : Measurable C := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply i).fst.prodMk (hclip i).subtype_mk
  let E (z : Fin m → X × ℝ) := ∑ i, |(z i).2 - clipPrediction R (z i).2|
  have hE : Measurable E :=
    Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).snd.sub (hclip i)).abs)
  let A (w : Fin m → X × Set.Icc (-R) R) :=
    empiricalData f (fun i => ((w i).1, ((w i).2 : ℝ)))
  have eq : empiricalData (m := m) f = fun z => A (C z) + E z := by
    funext z
    let a (θ : F) := ∑ i, |f θ (z i).1 - clipPrediction R (z i).2|
    let b (θ : F) := ∑ i, |f θ (z i).1 - (z i).2|
    have hb : BddBelow (Set.range b) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨θ, rfl⟩
      exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have ha : BddBelow (Set.range a) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨θ, rfl⟩
      exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have iden (θ : F) : b θ = a θ + E z := by
      dsimp [a, b, E]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => abs_decomposition_clipped_label hR (hf θ _)
    change (⨅ θ, b θ) = (⨅ θ, a θ) + E z
    apply le_antisymm
    · apply sub_le_iff_le_add.mp
      apply le_ciInf
      intro θ
      exact sub_le_iff_le_add.mpr ((ciInf_le hb θ).trans (iden θ).le)
    · apply le_ciInf
      intro θ
      rw [iden θ]
      exact add_le_add (ciInf_le ha θ) le_rfl
  rw [eq]
  exact (hm.comp hC).add hE

#print axioms empiricalData_measurable_iff_on_interval
end AbsolutePAC.Risk
